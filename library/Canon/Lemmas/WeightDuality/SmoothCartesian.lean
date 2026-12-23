import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.Products
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf

/-!
# Sheaves that are compatible with smooth inverse images

A sheaf on the lisse-étale site of an algebraic quotient stack is compatible with all inverse images
if it is compatible with those along smooth maps: a map `p ⟶ q` is a section of the smooth map from
the product of `p` and `q` to `p`, followed by the smooth map to `q`.

## Main results

* `WeightDuality.exists_smooth_factorisation`: a map is a section of a smooth map, followed by a
  smooth map.
* `WeightDuality.isCartesian_of_smooth`
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack LisseEtale

namespace WeightDuality

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The image of a smooth point in a smooth algebra is smooth. -/
theorem isSmooth_mapPoint {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {x : S.Points A} (hx : IsSmooth x) (u : A →ₐ[k] B) (hu : u.toRingHom.Smooth) :
    IsSmooth (mapPoint u x) := by
  intro D _ _ I hI y f g h
  rw [← mapPoint_comp] at h
  obtain ⟨f₀, g', h₁, h₂, h₃⟩ := hx D I hI y (f.comp u) g h
  let : Algebra A B := u.toRingHom.toAlgebra
  let : Algebra A D := f₀.toRingHom.toAlgebra
  have : Algebra.Smooth A B := hu
  let fA : B →ₐ[A] D ⧸ I := ⟨f.toRingHom, fun a ↦ (congr($h₁ a)).symm⟩
  obtain ⟨f₁, h₄⟩ := Algebra.FormallySmooth.comp_surjective A B I hI fA
  have e (a : A) : f₁ (u a) = f₀ a := f₁.commutes a
  refine ⟨⟨f₁.toRingHom, fun c ↦ ?_⟩, g', ?_, h₂, ?_⟩
  · simp
  · ext b
    exact congr($h₄ b)
  · rw [← h₃, ← mapPoint_comp]
    exact congrArg (g' • mapPoint · x) (AlgHom.ext e)

/-- The map from the fibre product of two smooth schemes over the stack to the first one is
smooth. -/
theorem smooth_of_existsUnique {p q : LisseEtale S F} {E : CommAlgCat.{0} k} {i : p.ring →ₐ[k] E}
    {j : q.ring →ₐ[k] E} {t : S.Group E} (hfin : (i.comp p.structureMap).toRingHom.FiniteType)
    (hF : j.comp q.structureMap = i.comp p.structureMap)
    (ht : t • mapPoint i p.point = mapPoint j q.point)
    (hE : ∀ (B : Type) [CommRing B] [Algebra k B] (f : p.ring →ₐ[k] B) (g : q.ring →ₐ[k] B)
      (u : S.Group B), g.comp q.structureMap = f.comp p.structureMap →
        u • mapPoint f p.point = mapPoint g q.point →
          ∃! a : E →ₐ[k] B, a.comp i = f ∧ a.comp j = g ∧ mapGroup a t = u) :
    i.toRingHom.Smooth := by
  have := Algebra.FormallyUnramified.of_isSeparable k F
  let : Algebra p.ring E := i.toRingHom.toAlgebra
  have : IsScalarTower k p.ring E := .of_algebraMap_eq fun c ↦ (i.commutes c).symm
  have : IsNoetherianRing p.ring := by
    let : Algebra F p.ring := p.structureMap.toRingHom.toAlgebra
    have : Algebra.FiniteType F p.ring := p.finiteType
    exact Algebra.FiniteType.isNoetherianRing F p.ring
  have h₀ : Algebra.FinitePresentation p.ring E :=
    Algebra.FinitePresentation.of_finiteType.1 (RingHom.FiniteType.of_comp_finiteType hfin)
  suffices Algebra.FormallySmooth p.ring E from RingHom.smooth_algebraMap.2 ⟨this, h₀⟩
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI a ↦ ?_
  let : Algebra k B := ((algebraMap p.ring B).comp (algebraMap k p.ring)).toAlgebra
  have : IsScalarTower k p.ring B := .of_algebraMap_eq fun _ ↦ rfl
  let π := Ideal.Quotient.mkₐ k I
  let b : E →ₐ[k] B ⧸ I := a.restrictScalars k
  let f₁ : p.ring →ₐ[k] B := IsScalarTower.toAlgHom k p.ring B
  have h₁ : π.comp f₁ = b.comp i := AlgHom.ext fun c ↦ (a.commutes c).symm
  obtain ⟨f₂, g₂, h₂, h₃, h₄⟩ := q.isSmooth B I hI (mapPoint f₁ p.point) (b.comp j)
    (mapGroup b t)⁻¹ (by
      rw [mapPoint_comp, ← ht, mapPoint_smul, inv_smul_smul, ← mapPoint_comp, ← mapPoint_comp, h₁])
  obtain ⟨f', ⟨h₅, h₆, h₇⟩, -⟩ := hE B f₁ f₂ g₂⁻¹
    (Algebra.FormallyUnramified.ext I ⟨2, hI⟩ fun c ↦
      congr($h₂ (q.structureMap c)).trans ((congrArg b congr($hF c)).trans
        congr($h₁ (p.structureMap c)).symm))
    (by rw [← h₄, inv_smul_smul])
  refine ⟨⟨f'.toRingHom, fun c ↦ congr($h₅ c)⟩, AlgHom.ext fun x ↦ ?_⟩
  have h₈ : π.comp f' = b := (hE _ (b.comp i) (b.comp j) (mapGroup b t)
      (by rw [AlgHom.comp_assoc, hF, AlgHom.comp_assoc])
      (by rw [mapPoint_comp, ← mapPoint_smul, ht, mapPoint_comp])).unique
    ⟨by rw [AlgHom.comp_assoc, h₅, h₁], by rw [AlgHom.comp_assoc, h₆, h₂],
      by rw [mapGroup_comp, h₇, map_inv, h₃, inv_inv]⟩ ⟨rfl, rfl, rfl⟩
  exact congr($h₈ x)

/-- A map of schemes over an algebraic quotient stack is a section of a smooth map, followed by a
smooth map. -/
theorem exists_smooth_factorisation [S.IsAlgebraic] {p q : LisseEtale S F} (f : p ⟶ q) :
    ∃ (r : LisseEtale S F) (i : p ⟶ r) (u : r ⟶ p) (v : r ⟶ q), u.algHom.toRingHom.Smooth ∧
      v.algHom.toRingHom.Smooth ∧ i ≫ u = 𝟙 p ∧ i ≫ v = f := by
  obtain ⟨E, i, j, t, hfin, hF, ht, hE⟩ := exists_productRing p q
  have hi := smooth_of_existsUnique hfin hF ht hE
  have hj : j.toRingHom.Smooth := smooth_of_existsUnique (p := q) (q := p) (t := t⁻¹) (hF ▸ hfin)
    hF.symm (by rw [← ht, inv_smul_smul]) fun B _ _ f g u h hu ↦ by
      obtain ⟨a, ⟨h₁, h₂, h₃⟩, h₄⟩ := hE B g f u⁻¹ h.symm (by rw [← hu, inv_smul_smul])
      exact ⟨a, ⟨h₂, h₁, by rw [map_inv, h₃, inv_inv]⟩, fun a' ⟨h₅, h₆, h₇⟩ ↦
        h₄ a' ⟨h₆, h₅, by rw [← h₇, map_inv, inv_inv]⟩⟩
  let r : LisseEtale S F := ⟨⟨E, i.comp p.structureMap, mapPoint i p.point⟩, hfin,
    isSmooth_mapPoint p.isSmooth i hi⟩
  obtain ⟨a, ⟨h₁, h₂, h₃⟩, -⟩ := hE p.ring (.id k _) f.algHom f.translation
    f.comp_structureMap (by rw [mapPoint_id, f.translation_smul])
  refine ⟨r, .mk (q := r) a ?_ 1 ?_, .mk (p := r) i rfl 1 (one_smul _ _),
    .mk (p := r) j hF t ht, hi, hj, Hom.ext h₁ ?_, Hom.ext h₂ ?_⟩
  · exact (AlgHom.comp_assoc ..).symm.trans (congrArg (·.comp p.structureMap) h₁)
  · exact (one_smul _ _).trans (((mapPoint_id _).symm.trans
      (congrArg (mapPoint · p.point) h₁.symm)).trans (mapPoint_comp ..))
  · exact (mul_one _).trans (map_one (mapGroup a))
  · exact (mul_one _).trans h₃

variable {R : Type} [CommRing R] {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- A sheaf is compatible with all inverse images, if its sections are compatible with the smooth
ones. -/
theorem isCartesian_of_smooth [S.IsAlgebraic] (h : ∀ {p q : LisseEtale S F} (f : p ⟶ q),
    f.algHom.toRingHom.Smooth → Weil.IsInverseImageOnSections K f) : IsCartesian S F R K :=
  fun _ _ _ p q _ _ f _ _ _ T ↦ by
  obtain ⟨r, i, u, v, hu, hv, hi, rfl⟩ := exists_smooth_factorisation f
  have e {x y z : LisseEtale S F} (f : x ⟶ y) (g : y ⟶ z) (s : K.obj.obj (op z)) :
      K.obj.map (f ≫ g).op s = K.obj.map f.op (K.obj.map g.op s) :=
    congr($(K.obj.map_comp g.op f.op) s)
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨r', q', a, b, g, s, ha, hb, ⟨Q, hQ⟩, w, hs⟩ :=
      (h v hv (T.comap i.algHom.toRingHom)).1 (K.obj.map u.op t)
    obtain ⟨p', c, d, T', hc, w', hT, -⟩ := ha.exists_pullback T Q hQ.symm
    refine ⟨p', q', c, b, d ≫ g, s, hc, hb, ⟨T', hT⟩, ?_, ?_⟩
    · rw [← Category.assoc, w', Category.assoc, w, Category.assoc]
    · rw [e, ← hs, ← e, ← e, ← w', Category.assoc, hi, Category.comp_id]
  · refine (h v hv (T.comap i.algHom.toRingHom)).2 s ?_
    rw [e] at hs
    obtain ⟨r', p', a, b, g, s', ha, hb, ⟨Q, hQ⟩, w, hs'⟩ :=
      (h u hu (T.comap i.algHom.toRingHom)).1 (K.obj.map v.op s)
    obtain ⟨p'', c, d, T', hc, w', rfl, rfl⟩ := ha.exists_pullback T Q hQ.symm
    have hdg : IsEtale (d ≫ g) := hb.of_comp (by
      rwa [Category.assoc, ← w, ← Category.assoc, ← w', Category.assoc, hi, Category.comp_id])
    have h₁ := Weil.vanishesAt_map c hs
    rw [← e, w', e, hs', ← e] at h₁
    have h₂ := Weil.vanishesAt_map g (T := T'.comap d.algHom.toRingHom)
      (Weil.vanishesAt_of_map hdg h₁)
    rw [← hs'] at h₂
    exact hQ ▸ Weil.vanishesAt_of_map ha h₂

end WeightDuality

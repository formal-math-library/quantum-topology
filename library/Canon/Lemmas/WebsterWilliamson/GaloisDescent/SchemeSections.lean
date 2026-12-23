import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstructibleSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InducedTopology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointSheaf
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.InverseImageExact

/-!
# The inverse image on the schemes over the algebraic closure

Let `F` be an algebraic extension of a finite field `k`. The schemes over `k` have an extension of
scalars to `F`. The sections of a system of sheaves over `k` are sections of its inverse image over
the extension of scalars. Every section of the inverse image comes locally from these.

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale.extendFunctor F`: the extension of scalars.
* `WebsterWilliamson.QuotientStack.pullSection K m f`: the inverse image of a section over `k`.

## Main results

* `WebsterWilliamson.QuotientStack.exists_pullSection_eq`
* `WebsterWilliamson.QuotientStack.vanishesAt_pullSection_iff`
-/

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The extension of scalars of an étale map is étale. -/
theorem RingHom.Etale.tensorProduct_map {L A B : Type} (F : Type) [CommRing L] [CommRing F]
    [Algebra L F] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B] {u : A →ₐ[L] B}
    (h : u.toRingHom.Etale) : (Algebra.TensorProduct.map (AlgHom.id L F) u).toRingHom.Etale := by
  let v := Algebra.TensorProduct.map (AlgHom.id L F) u
  let : Algebra A B := u.toRingHom.toAlgebra
  let : Algebra (F ⊗[L] A) (F ⊗[L] B) := v.toRingHom.toAlgebra
  let : Algebra A (F ⊗[L] B) := ((algebraMap B (F ⊗[L] B)).comp u.toRingHom).toAlgebra
  have : IsScalarTower L A B := .of_algebraMap_eq' u.comp_algebraMap.symm
  have : IsScalarTower A B (F ⊗[L] B) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (F ⊗[L] A) (F ⊗[L] B) := .of_algebraMap_eq fun a ↦
    (Algebra.TensorProduct.map_tmul (AlgHom.id L F) u 1 a).symm
  have : IsScalarTower F (F ⊗[L] A) (F ⊗[L] B) := .of_algebraMap_eq fun c ↦
    ((Algebra.TensorProduct.map_tmul (AlgHom.id L F) u c 1).trans (by rw [map_one]; rfl)).symm
  have : IsScalarTower L (F ⊗[L] A) (F ⊗[L] B) := .of_algebraMap_eq' v.comp_algebraMap.symm
  have : Algebra.IsPushout A B (F ⊗[L] A) (F ⊗[L] B) :=
    (Algebra.IsPushout.comp_iff L A F (F ⊗[L] A)).1 inferInstance
  exact RingHom.Etale.isStableUnderBaseChange A B (F ⊗[L] A) (F ⊗[L] B) h

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace LisseEtale

variable {p p' : LisseEtale S F} {q r : LisseEtale S k} {m n : ℕ}

/-- A map of charts that is linear over `F`, as a map of schemes. -/
def ofChartMap (g : p.toChart m ⟶ p'.toChart n) (h : g.power = 0) : p ⟶ p' :=
  .mk g.algHom (AlgHom.ext fun c ↦ by
    have := g.algHom_frobenius c
    rwa [h, zpow_zero] at this) g.translation g.translation_smul

theorem chartMap_ofChartMap (g : p.toChart m ⟶ p'.toChart n) (h : g.power = 0) :
    chartMap (ofChartMap g h) g.level_le = g :=
  Chart.Hom.ext rfl h.symm rfl

variable (F) in
/-- The extension of scalars to `F` of the schemes over `k`. -/
def extendFunctor : LisseEtale S k ⥤ LisseEtale S F where
  obj q := q.isSmooth.scheme F
  map e := ofChartMap (extendMap F 0 e) rfl
  map_id q := chartMap_injective (h := le_refl 0) <|
    (extend_hom_ext rfl (by simp) : extendMap F 0 (𝟙 q) = 𝟙 _)
  map_comp e e' := chartMap_injective (h := le_refl 0) <|
    (chartMap_ofChartMap (extendMap F 0 (e ≫ e')) rfl).trans (extendMap_comp F 0 e e')

/-- The extension of scalars of an étale morphism is étale. -/
theorem IsEtale.extendFunctor {e : q ⟶ r} (he : IsEtale e) :
    IsEtale ((extendFunctor F).map e) := by
  have h : extendAlgHom (extendProj 0 q ≫ (toAffine S k).map e) 0 =
      Algebra.TensorProduct.map (AlgHom.id k F) e.algHom :=
    Algebra.TensorProduct.ext' fun c b ↦ by
      refine (Algebra.TensorProduct.productMap_apply_tmul ..).trans ?_
      have h₁ : (Chart.frobenius k F ^ (0 : ℤ)).symm c = c := by
        rw [zpow_zero]
        rfl
      refine (congrArg (fun c : F ↦ (c ⊗ₜ[k] (1 : q.ring) : F ⊗[k] q.ring) * 1 ⊗ₜ e.algHom b)
        h₁).trans ?_
      exact (Algebra.TensorProduct.tmul_mul_tmul c 1 1 (e.algHom b)).trans
        (congr_arg₂ _ (mul_one c) (one_mul _))
  have h' := RingHom.Etale.tensorProduct_map F he
  rw [← h] at h'
  exact h'

variable (m) in
/-- A map to the extension of scalars of a scheme `q` gives a map to `q`. -/
def transpose (f : p ⟶ (extendFunctor F).obj q) :
    (Chart.toAffine S F).obj (p.toChart m) ⟶ (toAffine S k).obj q :=
  (Chart.toAffine S F).map (chartMap f (le_refl m)) ≫ extendProj m q

theorem transpose_injective : Function.Injective (transpose (F := F) (p := p) (q := q) m) :=
  fun _ _ h ↦ chartMap_injective (h := le_refl m) (extend_hom_ext rfl h)

theorem transpose_comp (g : p' ⟶ p) (f : p ⟶ (extendFunctor F).obj q) :
    transpose m (g ≫ f) = (Chart.toAffine S F).map (chartMap g (le_refl m)) ≫ transpose m f := by
  have h := (Chart.toAffine S F).map_comp (chartMap g (le_refl m)) (chartMap f (le_refl m))
  rw [chartMap_comp] at h
  exact congr($h ≫ extendProj m q).trans (Category.assoc _ _ _)

theorem transpose_comp_map (f : p ⟶ (extendFunctor F).obj r) (e : r ⟶ q) :
    transpose m (f ≫ (extendFunctor F).map e) = transpose m f ≫ (toAffine S k).map e :=
  (transpose_comp f _).trans (congr((Chart.toAffine S F).map (chartMap f (le_refl m)) ≫
    $(extendMap_comp_proj F m e)).trans (Category.assoc _ _ _).symm)

/-- The map from the extension of scalars of a scheme to the scheme. -/
def projection (q : LisseEtale S k) :
    PrimeSpectrum ((extendFunctor F).obj q).ring → PrimeSpectrum q.ring :=
  PrimeSpectrum.comap (extendProj (F := F) 0 q).algHom.toRingHom

theorem projection_surjective (q : LisseEtale S k) :
    Function.Surjective (projection (F := F) q) :=
  comap_extendProj_surjective 0 q

theorem comap_projection {f : p ⟶ (extendFunctor F).obj q} {e : q ⟶ r}
    {g : p ⟶ (extendFunctor F).obj r} (h : f ≫ (extendFunctor F).map e = g)
    (T : PrimeSpectrum p.ring) :
    (projection q (T.comap f.algHom.toRingHom)).comap e.algHom.toRingHom =
      projection r (T.comap g.algHom.toRingHom) := by
  subst h
  exact congr(PrimeSpectrum.comap ($(extendMap_comp_proj F 0 e)).algHom.toRingHom
    (T.comap f.algHom.toRingHom)).symm

/-- Étale morphisms of schemes over `k` and the extension of scalars: two points over the same point
come from one point. -/
theorem exists_projection_eq {e : r ⟶ q} (he : IsEtale e)
    (T : PrimeSpectrum ((extendFunctor F).obj q).ring) (y : PrimeSpectrum r.ring)
    (h : projection q T = y.comap e.algHom.toRingHom) :
    ∃ T' : PrimeSpectrum ((extendFunctor F).obj r).ring,
      T'.comap ((extendFunctor F).map e).algHom.toRingHom = T ∧ projection r T' = y := by
  obtain ⟨Q, f, b, hf, hb, z, rfl, rfl⟩ :=
    Chart.exists_isEtale_comp_eq (a := extendProj (F := F) 0 q) he T y h
  have hQ : Q.level ≤ 0 := hf.level_eq.le
  have h₁ : extendHom b 0 hQ ≫ extendMap F 0 e = f := by
    refine extend_hom_ext ?_ (by simpa using hb)
    rw [Chart.power_comp, power_extendHom, power_extendMap, hf.power_eq, add_zero]
  exact ⟨z.comap (extendHom b 0 hQ).algHom.toRingHom,
    congr(PrimeSpectrum.comap ($h₁).algHom.toRingHom z),
    congr(PrimeSpectrum.comap ($(extendHom_comp_proj b 0 hQ)).algHom.toRingHom z)⟩

end LisseEtale

namespace Chart.Model

open LisseEtale

variable {p : LisseEtale S F} {q r : LisseEtale S k} {m : ℕ} (M : (p.toChart m).Model)

/-- The map from a scheme to the extension of scalars of a model. -/
def toExtend : p ⟶ (extendFunctor F).obj M.scheme :=
  ofChartMap (extendHom M.hom 0 (le_refl m)) rfl

theorem isEtale_toExtend : LisseEtale.IsEtale M.toExtend :=
  M.etale_extendHom 0

theorem transpose_toExtend : transpose m M.toExtend = M.hom :=
  extendHom_comp_proj M.hom 0 (le_refl m)

theorem projection_comap_surjective : Function.Surjective fun T : PrimeSpectrum p.ring ↦
    projection M.scheme (T.comap M.toExtend.algHom.toRingHom) := fun y ↦ by
  obtain ⟨T, hT⟩ := M.comap_surjective y
  exact ⟨T, congr(PrimeSpectrum.comap ($(M.transpose_toExtend)).algHom.toRingHom T).trans hT⟩

variable {M} in
theorem isEtale_of_comp {e : M.scheme ⟶ q}
    (he : LisseEtale.IsEtale (M.toExtend ≫ (extendFunctor F).map e)) : LisseEtale.IsEtale e :=
  M.isEtale (isEtale_chartMap (i := m) he)
    ((transpose_comp_map _ e).trans (by rw [transpose_toExtend]))

variable [S.IsAlgebraic]

variable {M} in
theorem ext_of_toExtend_comp {e e' : M.scheme ⟶ q}
    (h : M.toExtend ≫ (extendFunctor F).map e = M.toExtend ≫ (extendFunctor F).map e') : e = e' :=
  M.hom_ext (by rw [← transpose_toExtend, ← transpose_comp_map, h, transpose_comp_map])

variable (m) in
/-- Two maps to extensions of scalars factor through the extension of scalars of a common model. -/
theorem exists_toExtend_comp_eq (f : p ⟶ (extendFunctor F).obj q)
    (g : p ⟶ (extendFunctor F).obj r) :
    ∃ (M : (p.toChart m).Model) (e : M.scheme ⟶ q) (e' : M.scheme ⟶ r),
      M.toExtend ≫ (extendFunctor F).map e = f ∧ M.toExtend ≫ (extendFunctor F).map e' = g := by
  obtain ⟨M, e, e', h, h'⟩ := exists_common (transpose m f) (transpose m g)
  exact ⟨M, e, e', transpose_injective (by rw [transpose_comp_map, transpose_toExtend, h]),
    transpose_injective (by rw [transpose_comp_map, transpose_toExtend, h'])⟩

end Chart.Model

open LisseEtale invariants

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem sheaf_map_comp [Algebra.IsSeparable k F] {R : Type} [CommRing R]
    (G : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) {p₁ p₂ p₃ : LisseEtale S F}
    (f : p₁ ⟶ p₂) (g : p₂ ⟶ p₃) (x : G.obj.obj (op p₃)) :
    G.obj.map (f ≫ g).op x = G.obj.map f.op (G.obj.map g.op x) :=
  congr($(G.obj.map_comp g.op f.op) x)

variable [S.IsAlgebraic] {R : Type} [CommRing R]
  (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)) {m n : ℕ} {p p' : LisseEtale S F}
  {q r : LisseEtale S k}

variable (F) in
/-- The sheaves of the inverse image on the schemes over the algebraic extension `F`. -/
abbrev levelImage (m : ℕ) : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  levelSheaf ((toWeilSheaf S F R).obj K) m

/-- The inverse image of a section under a map to the extension of scalars of a scheme. -/
def pullSection (m : ℕ) (f : p ⟶ (extendFunctor F).obj q) :
    (K.obj (op m)).obj.obj (op q) →ₗ[R] (levelImage F K m).obj.obj (op p) :=
  ((levelImage F K m).obj.map f.op).hom ∘ₗ (invariants _ m q).subtype ∘ₗ unitSection F K m q

variable {K}

theorem map_pullSection (g : p' ⟶ p) (f : p ⟶ (extendFunctor F).obj q)
    (s : (K.obj (op m)).obj.obj (op q)) : (levelImage F K m).obj.map g.op (pullSection K m f s) =
      pullSection K m (g ≫ f) s :=
  (sheaf_map_comp ..).symm

theorem pullSection_map (f : p ⟶ (extendFunctor F).obj q) (e : q ⟶ r)
    (s : (K.obj (op m)).obj.obj (op r)) : pullSection K m f ((K.obj (op m)).obj.map e.op s) =
      pullSection K m (f ≫ (extendFunctor F).map e) s := by
  have h := map_unitSection (F := F) e (le_refl m) s
  have h' : K.map (homOfLE (le_refl m)).op = 𝟙 _ := K.map_id _
  rw [h'] at h
  refine Eq.trans ?_ (sheaf_map_comp (levelImage F K m) f ((extendFunctor F).map e) _).symm
  exact congrArg (fun x ↦ (levelImage F K m).obj.map f.op x.1) h.symm

theorem pullSection_app (f : p ⟶ (extendFunctor F).obj q) (h : m ≤ n)
    (s : (K.obj (op n)).obj.obj (op q)) :
    pullSection K m f ((K.map (homOfLE h).op).hom.app (op q) s) =
      ((levelSystem ((toWeilSheaf S F R).obj K)).map (homOfLE h).op).hom.app (op p)
        (pullSection K n f s) := by
  have h₁ := map_unitSection (F := F) (𝟙 q) h s
  have h₂ (t : (K.obj (op m)).obj.obj (op q)) : (K.obj (op m)).obj.map (𝟙 q).op t = t :=
    congr($((K.obj (op m)).obj.map_id _) t)
  rw [h₂] at h₁
  let g : q.extend F m ⟶ q.extend F n := LisseEtale.chartMap (𝟙 ((extendFunctor F).obj q)) h
  have h₃ : (Chart.toAffine S F).map g ≫ extendProj n q =
      extendProj m q ≫ (toAffine S k).map (𝟙 q) :=
    AffineScheme.hom_ext rfl (congr_arg₂ _ ((map_one _).trans (map_one _).symm) rfl)
  have h₄ : ((toWeilSheaf S F R).obj K).obj.map g.op (unitSection F K n q s).1 =
      (unitSection F K m q ((K.map (homOfLE h).op).hom.app (op q) s)).1 :=
    (pull_eq g h (unitSection F K n q s)).symm.trans
      (congr(pull $h₃ h (unitSection F K n q s)).trans (congrArg Subtype.val h₁))
  refine (congrArg ((levelImage F K m).obj.map f.op) h₄.symm).trans ?_
  exact congr($(((levelSystem ((toWeilSheaf S F R).obj K)).map (homOfLE h).op).hom.naturality f.op)
    (unitSection F K n q s).1).symm

theorem pullSection_toExtend_injective (M : (p.toChart m).Model) :
    Function.Injective (pullSection K m M.toExtend) := fun _ _ h ↦
  (bijective_unitSection (F := F) m M.scheme).1 (M.ext_of_pull rfl h)

/-- Locally, every section of the inverse image comes from a section over a model. -/
theorem exists_pullSection_eq (x : (levelImage F K m).obj.obj (op p)) (T : PrimeSpectrum p.ring) :
    ∃ (p' : LisseEtale S F) (f : p' ⟶ p) (M : (p'.toChart m).Model)
      (s : (K.obj (op m)).obj.obj (op M.scheme)), LisseEtale.IsEtale f ∧
        T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
          pullSection K m M.toExtend s = (levelImage F K m).obj.map f.op x := by
  obtain ⟨U, hU, h⟩ := exists_pull_unit_eq (P := p.toChart m) x
  obtain ⟨Q, g, hg, hg', hT⟩ := hU T
  obtain ⟨p', f, e, hf, -, he, hf'⟩ := exists_scheme hg'
  obtain ⟨M, s, hs⟩ := h _ (LisseEtale.chartMap f le_rfl) (he ▸ U.downward_closed hg e.hom)
  exact ⟨p', f, M, s, hf, hf' hT, hs⟩

/-- If a section over `k` vanishes near a point, then so does its inverse image near a point
above. -/
theorem vanishesAt_pullSection {f : p ⟶ (extendFunctor F).obj q}
    {s : (K.obj (op m)).obj.obj (op q)} {T : PrimeSpectrum p.ring}
    (h : Weil.VanishesAt (K.obj (op m)) s (projection q (T.comap f.algHom.toRingHom))) :
    Weil.VanishesAt (levelImage F K m) (pullSection K m f s) T := by
  obtain ⟨r, e, he, ⟨y, hy⟩, h⟩ := h
  obtain ⟨T', hT', -⟩ := exists_projection_eq he (T.comap f.algHom.toRingHom) y hy.symm
  obtain ⟨p', g, f', U, hg, hgf, hU, -⟩ :=
    he.extendFunctor.exists_pullback (f := f) T T' hT'.symm
  exact ⟨p', g, hg, ⟨U, hU⟩, by rw [map_pullSection, hgf, ← pullSection_map, h, map_zero]⟩

/-- A section over `k` vanishes near a point if and only if its inverse image under an étale map
vanishes near a point above. -/
theorem vanishesAt_pullSection_iff {f : p ⟶ (extendFunctor F).obj q} (hf : LisseEtale.IsEtale f)
    {s : (K.obj (op m)).obj.obj (op q)} {T : PrimeSpectrum p.ring} :
    Weil.VanishesAt (levelImage F K m) (pullSection K m f s) T ↔
      Weil.VanishesAt (K.obj (op m)) s (projection q (T.comap f.algHom.toRingHom)) := by
  refine ⟨?_, vanishesAt_pullSection⟩
  rintro ⟨p', g, hg, ⟨T, rfl⟩, h⟩
  obtain ⟨M, e, -, he, -⟩ := Chart.Model.exists_toExtend_comp_eq m (g ≫ f) (g ≫ f)
  refine ⟨M.scheme, e, Chart.Model.isEtale_of_comp (he ▸ hg.comp hf),
    ⟨projection _ (T.comap M.toExtend.algHom.toRingHom), comap_projection he T⟩,
      pullSection_toExtend_injective (F := F) M ?_⟩
  rw [pullSection_map, he, ← map_pullSection, h, map_zero]

end WebsterWilliamson.QuotientStack

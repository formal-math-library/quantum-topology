import Canon.Lemmas.Supplements.WebsterWilliamson.StalkSections

/-!
# Cocycles that represent the stalks of a cohomology sheaf

## Main results

* `Supplements.WebsterWilliamson.hasStalkSections_homology`: finitely many sections represent the
  stalks of the homology of a short complex of sheaves, if finitely many cocycles represent the
  local cocycles up to coboundaries.
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack QuotientStack.LisseEtale
  QuotientStack.GeometricPoint

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]

/-- If two sections have the same germ, then they agree on an étale neighbourhood. -/
theorem exists_map_eq_of_germ_eq {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    {P Q : GeometricPoint S F} (a : Q ⟶ P) {s t : K.obj.obj (op Q.scheme)}
    (h : germ K a s = germ K a t) :
    ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ Q), K.obj.map b.1.op s = K.obj.map b.1.op t := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  rw [← sub_eq_zero, ← map_sub, germ_eq_zero_iff] at h
  obtain ⟨q, g, hg, ⟨T, hT⟩, h⟩ := h
  obtain ⟨Q', b, c, e, -⟩ := Q.exists_lift (𝟙 _) hg T hT.symm
  refine ⟨Q', b, ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← Category.comp_id b.1, e, op_comp, K.obj.map_comp]
  exact (congrArg (K.obj.map c.op) h).trans (map_zero _)

section Exact

variable {X : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))}

/-- If the image of a section in an exact sequence has the germ zero, then the section comes from
the first sheaf near the point. -/
theorem exists_map_eq_of_germ_eq_zero (hX : X.Exact) {P Q : GeometricPoint S F} (a : Q ⟶ P)
    {s : X.X₂.obj.obj (op Q.scheme)} (hs : germ X.X₃ a (X.g.hom.app _ s) = 0) :
    ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ Q) (y : X.X₁.obj.obj (op Q'.scheme)),
      X.f.hom.app _ y = X.X₂.obj.map b.1.op s := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  rw [germ_app] at hs
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hX.map P.toPoint.sheafFiber) _ hs
  obtain ⟨Q₁, f, t, rfl⟩ := exists_germ_eq y
  obtain ⟨W, b, c, hbc⟩ : ∃ (W : GeometricPoint S F) (b : W ⟶ Q) (c : W ⟶ Q₁), b ≫ a = c ≫ f :=
    have ⟨_, b, c, _⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk a) (Over.mk f)
    ⟨_, b.left, c.left, (Over.w b).trans (Over.w c).symm⟩
  have h : germ X.X₂ (b ≫ a) (X.f.hom.app _ (X.X₁.obj.map c.1.op t)) =
      germ X.X₂ (b ≫ a) (X.X₂.obj.map b.1.op s) := by
    rw [germ_map, ← hy, germ_app, hbc, germ_map]
    rfl
  obtain ⟨Q', d, hd⟩ := exists_map_eq_of_germ_eq _ h
  refine ⟨Q', d ≫ b, X.X₁.obj.map (d ≫ c).1.op t, ?_⟩
  have h₁ : X.f.hom.app _ (X.X₁.obj.map (d ≫ c).1.op t) =
      X.X₂.obj.map d.1.op (X.f.hom.app _ (X.X₁.obj.map c.1.op t)) :=
    (congrArg (X.f.hom.app _) congr($(X.X₁.obj.map_comp c.1.op d.1.op) t)).trans
      congr($(X.f.hom.naturality d.1.op) _)
  exact h₁.trans (hd.trans congr($(X.X₂.obj.map_comp b.1.op d.1.op) s).symm)

end Exact

variable (X : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)))

/-- Let `W` be a module of cocycles near every point `T` of a scheme. Modulo coboundaries it is
finite, near all specialisations of `T` it represents the cocycles, and only coboundaries in `W`
become coboundaries there. Then finitely many sections represent the stalks of the homology. -/
theorem hasStalkSections_homology (hX : ∀ (p : LisseEtale S F) (T : PrimeSpectrum p.ring),
    ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧ T ∈ Set.range (Weil.spectrumMap f) ∧
      ∃ W : Submodule R (X.X₂.obj.obj (op q)), (∀ w ∈ W, X.g.hom.app _ w = 0) ∧
        (∃ s : Set (X.X₂.obj.obj (op q)), s.Finite ∧ ∀ w ∈ W, ∃ w' ∈ s, ∃ y,
          X.f.hom.app _ y = w - w') ∧ ∀ (Q : GeometricPoint S F) (g : Q.scheme ⟶ q),
            T ⤳ Weil.spectrumMap (g ≫ f) Q.prime →
              (∀ s, X.g.hom.app _ s = 0 → ∃ w ∈ W, ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ Q),
                ∃ y, X.f.hom.app _ y = X.X₂.obj.map b.1.op (s - X.X₂.obj.map g.op w)) ∧
              ∀ w ∈ W, (∃ y, X.f.hom.app _ y = X.X₂.obj.map g.op w) →
                ∃ y, X.f.hom.app _ y = w) : HasStalkSections X.homology := fun p T ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨q, f, hf, hT, W, hW, ⟨s, hs, hs'⟩, hW'⟩ := hX p T
  have e₁ : (ShortComplex.mk _ _ X.iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ X.cyclesIsKernel
  have e₂ : (ShortComplex.mk _ _ X.toCycles_comp_homologyπ).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ X.homologyIsCokernel
  -- sections of the sheaf of cocycles
  have hi (r : LisseEtale S F) : Function.Injective (X.iCycles.hom.app (op r)) :=
    (ModuleCat.mono_iff_injective ((sectionsAt r).map X.iCycles)).1 inferInstance
  have hi' {r : LisseEtale S F} {s : X.X₂.obj.obj (op r)} (hs : X.g.hom.app _ s = 0) :
      ∃ z, X.iCycles.hom.app _ z = s :=
    (ShortComplex.moduleCat_exact_iff _).1
      (e₁.map_of_mono_of_preservesKernel (sectionsAt r) inferInstance inferInstance) s hs
  have hf' {r : LisseEtale S F} (y : X.X₁.obj.obj (op r)) :
      X.iCycles.hom.app _ (X.toCycles.hom.app _ y) = X.f.hom.app _ y :=
    congr(($X.toCycles_i).hom.app _ y)
  have hπ {r : LisseEtale S F} (y : X.X₁.obj.obj (op r)) :
      X.homologyπ.hom.app _ (X.toCycles.hom.app _ y) = 0 :=
    congr(($X.toCycles_comp_homologyπ).hom.app _ y)
  let i := X.iCycles.hom.app (op q)
  let π := X.homologyπ.hom.app (op q)
  refine ⟨q, f, hf, hT, (W.comap i.hom).map π.hom, ?_, fun {P Q} a g hg ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · classical
    let σ w := if h : ∃ z, i z = w then π h.choose else 0
    refine (hs.image σ).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, y, hy⟩ := hs' _ hz
    have h₁ : i (z - X.toCycles.hom.app _ y) = w := by
      rw [map_sub]
      exact sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 ((hf' y).trans hy).symm)
    have h₂ : ∃ z, i z = w := ⟨_, h₁⟩
    refine ⟨w, hw, (dif_pos h₂).trans ?_⟩
    rw [hi q (h₂.choose_spec.trans h₁.symm), map_sub]
    exact (congrArg (_ - ·) (hπ y)).trans (sub_zero _)
  · let φ : (W.comap i.hom).map π.hom →ₗ[R]
        (P.toPoint.sheafFiber.obj X.homology : ModuleCat.{0} R) :=
      ((germ X.homology a).hom ∘ₗ (X.homology.obj.map g.op).hom) ∘ₗ Submodule.subtype _
    refine (injective_iff_map_eq_zero φ).2 ?_
    rintro ⟨_, z, hz, rfl⟩ h
    obtain ⟨Q', b, y, hy⟩ := exists_map_eq_of_germ_eq_zero e₂ a (s := X.cycles.obj.map g.op z)
      ((congrArg (germ X.homology a) congr($(X.homologyπ.hom.naturality g.op) z)).trans h)
    have h₁ : X.f.hom.app _ y = X.X₂.obj.map (b.1 ≫ g).op (i z) := by
      rw [← hf', hy, op_comp, X.X₂.obj.map_comp]
      refine congr($(X.iCycles.hom.naturality b.1.op) _).trans ?_
      exact congrArg (X.X₂.obj.map b.1.op) congr($(X.iCycles.hom.naturality g.op) z)
    obtain ⟨y, hy⟩ := (hW' Q' (b.1 ≫ g) (by rwa [Category.assoc, spectrumMap_prime])).2 _ hz ⟨y, h₁⟩
    have h₂ : X.toCycles.hom.app _ y = z := hi q ((hf' y).trans hy)
    exact Subtype.ext (h₂ ▸ hπ y)
  · have : Epi (P.toPoint.sheafFiber.map X.homologyπ : _ ⟶ (_ : ModuleCat.{0} R)) := inferInstance
    obtain ⟨e, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 this x
    obtain ⟨Q₁, f₁, z₁, rfl⟩ := exists_germ_eq e
    obtain ⟨Q₂, b, c, hbc⟩ : ∃ (W : GeometricPoint S F) (b : W ⟶ Q) (c : W ⟶ Q₁), b ≫ a = c ≫ f₁ :=
      have ⟨_, b, c, _⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk a) (Over.mk f₁)
      ⟨_, b.left, c.left, (Over.w b).trans (Over.w c).symm⟩
    obtain ⟨w, hw, Q', d, y, hy⟩ :=
      (hW' Q₂ (b.1 ≫ g) (by rwa [Category.assoc, spectrumMap_prime])).1
        (X.iCycles.hom.app _ (X.cycles.obj.map c.1.op z₁)) congr(($X.iCycles_g).hom.app _ _)
    obtain ⟨z, rfl⟩ := hi' (hW w hw)
    refine ⟨⟨π z, z, hw, rfl⟩, ?_⟩
    let u := X.cycles.obj.map d.1.op (X.cycles.obj.map c.1.op z₁)
    let v := X.cycles.obj.map d.1.op (X.cycles.obj.map (b.1 ≫ g).op z)
    have h₁ : X.toCycles.hom.app _ y = u - v := hi _ <| (hf' y).trans <| hy.trans <| by
      rw [map_sub, map_sub]
      refine congrArg₂ (· - ·) congr($(X.iCycles.hom.naturality d.1.op) _).symm ?_
      refine .trans ?_ congr($(X.iCycles.hom.naturality d.1.op) _).symm
      exact congrArg (X.X₂.obj.map d.1.op) congr($(X.iCycles.hom.naturality (b.1 ≫ g).op) z).symm
    have h₂ : X.homologyπ.hom.app _ u = X.homologyπ.hom.app _ v := by
      rw [← sub_eq_zero, ← map_sub, ← h₁]
      exact hπ y
    have h₃ : X.homology.obj.map g.op (π z) = X.homologyπ.hom.app _ (X.cycles.obj.map g.op z) :=
      congr($(X.homologyπ.hom.naturality g.op) z).symm
    have h₄ : v = X.cycles.obj.map d.1.op (X.cycles.obj.map b.1.op (X.cycles.obj.map g.op z)) :=
      congrArg (X.cycles.obj.map d.1.op) congr($(X.cycles.obj.map_comp g.op b.1.op) z)
    refine (congrArg (germ X.homology a) h₃).trans ((germ_app ..).trans ?_)
    rw [← germ_map X.cycles b a, ← germ_map X.cycles d, ← h₄, ← germ_app, ← h₂, germ_app, hbc,
      germ_map, germ_map]

end Supplements.WebsterWilliamson

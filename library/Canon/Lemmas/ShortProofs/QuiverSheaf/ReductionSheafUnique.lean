/-
Two sheaves of algebras attached to `R` are isomorphic over the structure sheaf.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.ReductionSheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Uniqueness of the sheaf of algebras attached to `R`

The basic open sets `D(f)`, `f` of positive degree, form a basis of `Proj S`, and on each of them
a section is one fraction `r / f ^ k`.  So the sections and restrictions there determine the sheaf
up to an isomorphism commuting with the maps from the structure sheaf.

## Main results

* `ShortProofs.QuiverSheaf.isBasis_basicLocus`: the sets `D(f)` form a basis.
* `ShortProofs.QuiverSheaf.exists_iso_of_isReductionSheaf`: the sheaf is unique.
* `ShortProofs.QuiverSheaf.invertsOn_of_isReductionSheaf`: it is quasi-coherent.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace QuantumGroup
  QuantumGroup.QuiverFrobenius ShortProofs.QuiverReduction

universe u

namespace ShortProofs.QuiverSheaf

section Iso

variable {X : Scheme.{u}} {A A' : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A}
  {ι' : X.ringCatSheaf ⟶ A'}

/-- `InvertsOn` is invariant under isomorphisms over the structure sheaf. -/
theorem invertsOn_of_iso (φ : A ≅ A') (h : ι ≫ φ.hom = ι') {U : X.Opens} {g : Γ(X, U)}
    (hA : AlgebraSheaf.InvertsOn A ι U g) : AlgebraSheaf.InvertsOn A' ι' U g := by
  subst h
  let e : ∀ V : X.Opens, A.presheaf.obj (op V) ≃+* A'.presheaf.obj (op V) := fun V =>
    (((TopCat.Sheaf.forget RingCat.{u} X).mapIso φ).app (op V)).ringCatIsoToRingEquiv
  let i := (homOfLE (X.basicOpen_le g)).op
  have hres : ∀ a, A'.presheaf.map i (e U a) = e _ (A.presheaf.map i a) := fun a =>
    (ConcreteCategory.congr_hom (φ.hom.hom.naturality i) a).symm
  obtain ⟨hu, hs, hi⟩ := hA
  refine ⟨?_, fun y => ?_, fun a ha => ?_⟩
  · exact (hres _).symm ▸ hu.map (e _)
  · obtain ⟨a, n, ha⟩ := hs ((e _).symm y)
    refine ⟨e U a, n, (hres a).trans ?_⟩
    refine ((congrArg (e _) ha).trans (map_mul (e _) _ _)).trans (congrArg₂ (· * ·) ?_ (by simp))
    exact (hres _).symm.trans (congrArg _ (map_pow (e U) _ n))
  · obtain ⟨n, hn⟩ := hi ((e U).symm a) ((e _).injective (by
      rw [map_zero]
      exact (hres _).symm.trans ((congrArg _ ((e U).apply_symm_apply a)).trans ha)))
    refine ⟨n, ?_⟩
    have h1 := congrArg (e U) hn
    rwa [map_mul, map_pow, RingEquiv.apply_symm_apply, map_zero] at h1

end Iso

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
  {Z : Type} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z} {I : Ideal Z}
  {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d} {hFr : ∀ z b, Fr z * b = b * Fr z}

variable (σ I θ) in
/-- The semi-invariants of positive degree. -/
abbrev PosSemi :=
  Σ m : {m : ℕ // 0 < m}, σ.semiInvariants I θ m.1

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- The basic open sets of semi-invariants of positive degree form a basis. -/
theorem isBasis_basicLocus :
    Opens.IsBasis (Set.range fun p : PosSemi θ σ I => basicLocus p.2) := by
  refine Opens.isBasis_iff_nbhd.2 fun {U x} hx => ?_
  obtain ⟨n, t, hn, ht, hxt, htU⟩ := exists_basicOpen_le (𝒜 := σ.semiInvariantGrading I θ) hx
  obtain ⟨z, rfl⟩ := exists_eq_homogeneous ht
  exact ⟨_, ⟨⟨⟨n, hn⟩, z⟩, rfl⟩, hxt, htU⟩

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- `D(f g) = D(f) ∩ D(g)`. -/
theorem basicLocus_mul {m n : ℕ} (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n)
    (h : σ.semiInvariants I θ (m + n)) (hh : (h : Z) = f * g) :
    basicLocus h = basicLocus f ⊓ basicLocus g := by
  have e : σ.homogeneous I θ (m + n) h = σ.homogeneous I θ m f * σ.homogeneous I θ n g :=
    Subtype.ext (by simp [GlModuleAlgebra.homogeneous, Polynomial.monomial_mul_monomial, hh])
  change Proj.basicOpen _ _ = Proj.basicOpen _ _ ⊓ Proj.basicOpen _ _
  rw [e, Proj.basicOpen_mul]

section Presheaf

variable {X : TopCat} (F : X.Presheaf RingCat)

/-- Restricting twice is restricting once. -/
private theorem map_map_apply {U V W : Opens X} (h : W ≤ V) (h' : V ≤ U)
    (s : F.obj (op U)) :
    F.map (homOfLE h).op (F.map (homOfLE h').op s) = F.map (homOfLE (h.trans h')).op s := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

/-- Restriction to an equal open set is injective. -/
private theorem map_injective {V W : Opens X} (h : W = V) :
    Function.Injective (F.map (homOfLE h.le).op) := by
  subst h
  intro a b hab
  have e : F.map (homOfLE (le_refl W)).op = 𝟙 _ := F.map_id (op W)
  rwa [e] at hab

end Presheaf

variable (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr)

/-- The identifications of the sections on the basic open sets with the reduced algebras. -/
private abbrev Frame (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) (hFr : ∀ z b, Fr z * b = b * Fr z)
    (A : TopCat.Sheaf RingCat (Proj (σ.semiInvariantGrading I θ))) :=
  ∀ (m : ℕ) (f : σ.semiInvariants I θ m), 0 < m →
    (A.presheaf.obj (op (basicLocus f)) ≃+* CentralSections hℓ hℓ1 hq ξ hFr f)

variable {A A' : TopCat.Sheaf RingCat (Proj (σ.semiInvariantGrading I θ))}

/-- The identifications take restriction to `D(f g)` to multiplication by `g ^ k`. -/
private abbrev Restricts (e : Frame hℓ hℓ1 hq ξ hFr A) : Prop :=
  ∀ (m n : ℕ) (hm : 0 < m) (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n)
    (h : σ.semiInvariants I θ (m + n)), (h : Z) = f * g →
    ∀ (hle : basicLocus h ≤ basicLocus f) (s : A.presheaf.obj (op (basicLocus f))) (k : ℕ)
      (r : DetLocalizedQuantumQuiverAlgebra q Q d),
      r ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q)
          hℓ hℓ1 hq ξ θ (m * k) →
      (e m f hm s).IsFraction r k →
      (e (m + n) h (hm.trans_le (Nat.le_add_right m n))
        (A.presheaf.map (homOfLE hle).op s)).IsFraction (r * Fr g.1 ^ k) k

/-- The map of the sections on `D(f)` of one sheaf to those of the other. -/
private abbrev Frame.change (e : Frame hℓ hℓ1 hq ξ hFr A) (e' : Frame hℓ hℓ1 hq ξ hFr A') (m : ℕ)
    (hm : 0 < m) (f : σ.semiInvariants I θ m) :
    A.presheaf.obj (op (basicLocus f)) ≃+* A'.presheaf.obj (op (basicLocus f)) :=
  (e m f hm).trans (e' m f hm).symm

variable {e : Frame hℓ hℓ1 hq ξ hFr A} {e' : Frame hℓ hℓ1 hq ξ hFr A'}

include H in
/-- The change commutes with restriction to the basic open set of a product. -/
private theorem change_res_mul (h2 : Restricts e) (h2' : Restricts e') {m n N : ℕ} (hm : 0 < m)
    (hN : 0 < N) (hd : N = m + n) (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n)
    (h : σ.semiInvariants I θ N) (hh : (h : Z) = f * g) (hle : basicLocus h ≤ basicLocus f)
    (s : A.presheaf.obj (op (basicLocus f))) :
    Frame.change e e' N hN h (A.presheaf.map (homOfLE hle).op s) =
      A'.presheaf.map (homOfLE hle).op (Frame.change e e' m hm f s) := by
  subst hd
  obtain ⟨k, r, hr⟩ := exists_isFraction_eq f H (e m f hm s)
  rw [Frame.change, RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
  exact sections_ext hℓ hℓ1 hq ξ ((h2 m n hm f g h hh hle s k r.1 r.2 hr).trans
    (h2' m n hm f g h hh hle _ k r.1 r.2 (by
      rw [Frame.change, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]; exact hr)).symm)

include H in
/-- The change commutes with restriction to a smaller basic open set. -/
private theorem change_res (h2 : Restricts e) (h2' : Restricts e') {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n)
    (hgf : basicLocus g ≤ basicLocus f) (s : A.presheaf.obj (op (basicLocus f))) :
    Frame.change e e' n hn g (A.presheaf.map (homOfLE hgf).op s) =
      A'.presheaf.map (homOfLE hgf).op (Frame.change e e' m hm f s) := by
  let h : σ.semiInvariants I θ (m + n) := ⟨f.1 * g.1, σ.mul_semiInvariant _ θ f.2 g.2⟩
  have hD : basicLocus h = basicLocus g :=
    (basicLocus_mul f g h rfl).trans (inf_eq_right.2 hgf)
  apply map_injective A'.presheaf hD
  rw [map_map_apply A'.presheaf hD.le hgf,
    ← change_res_mul H h2 h2' hn (Nat.add_pos_left hm n) (add_comm m n) g f h (mul_comm f.1 g.1)
      hD.le, map_map_apply A.presheaf hD.le hgf]
  exact change_res_mul H h2 h2' hm _ rfl f g h rfl (hD.le.trans hgf) s

include H in
/-- The change on the basic open sets extends to a map of sheaves. -/
private theorem exists_hom (h2 : Restricts e) (h2' : Restricts e') :
    ∃ φ : A ⟶ A', ∀ (p : PosSemi θ σ I) (s : A.presheaf.obj (op (basicLocus p.2))),
      φ.hom.app (op (basicLocus p.2)) s = Frame.change e e' p.1 p.1.2 p.2 s := by
  let B : PosSemi θ σ I → (Proj (σ.semiInvariantGrading I θ)).Opens := fun p => basicLocus p.2
  let α : (inducedFunctor B).op ⋙ A.presheaf ⟶ (inducedFunctor B).op ⋙ A'.presheaf :=
    { app := fun p => RingCat.ofHom (Frame.change e e' p.unop.1 p.unop.1.2 p.unop.2).toRingHom
      naturality := fun p p' i => RingCat.hom_ext (RingHom.ext fun s =>
        change_res H h2 h2' p.unop.1.2 p'.unop.1.2 p.unop.2 p'.unop.2 (leOfHom i.unop.hom) s) }
  refine ⟨⟨TopCat.Sheaf.restrictHomEquivHom A.presheaf A' isBasis_basicLocus α⟩, fun p s => ?_⟩
  exact ConcreteCategory.congr_hom
    (TopCat.Sheaf.extend_hom_app A.presheaf A' isBasis_basicLocus α p) s

include H in
/-- **The sheaf of algebras attached to `R` is unique up to an isomorphism over the structure
sheaf.** -/
theorem exists_iso_of_isReductionSheaf
    {ι : (Proj (σ.semiInvariantGrading I θ)).ringCatSheaf ⟶ A}
    {ι' : (Proj (σ.semiInvariantGrading I θ)).ringCatSheaf ⟶ A'}
    (hA : IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ hFr A ι)
    (hA' : IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ hFr A' ι') :
    ∃ φ : A ≅ A', ι ≫ φ.hom = ι' := by
  obtain ⟨-, e, h1, h2⟩ := hA
  obtain ⟨-, e', h1', h2'⟩ := hA'
  obtain ⟨φ, hφ⟩ := exists_hom H (e := e) (e' := e') h2 h2'
  obtain ⟨ψ, hψ⟩ := exists_hom H (e := e') (e' := e) h2' h2
  refine ⟨⟨φ, ψ, ?_, ?_⟩, ?_⟩ <;>
    refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext _ _ isBasis_basicLocus fun p =>
      RingCat.hom_ext (RingHom.ext fun s => ?_))
  · change ψ.hom.app _ (φ.hom.app _ s) = s
    rw [hφ p, hψ p]
    simp
  · change φ.hom.app _ (ψ.hom.app _ s) = s
    rw [hψ p, hφ p]
    simp
  · change φ.hom.app _ (ι.hom.app _ s) = ι'.hom.app _ s
    rw [hφ p]
    obtain ⟨k, r, rfl⟩ := exists_eq_fractionFunction p.2 p.1.2 s
    exact (e' p.1 p.2 p.1.2).symm_apply_eq.2
      (sections_ext hℓ hℓ1 hq ξ ((h1 p.1 p.1.2 p.2 k r).trans (h1' p.1 p.1.2 p.2 k r).symm))

include H in
/-- **The sheaf is quasi-coherent.** -/
theorem invertsOn_of_isReductionSheaf {ι : (Proj (σ.semiInvariantGrading I θ)).ringCatSheaf ⟶ A}
    (hA : IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ hFr A ι)
    (U : (Proj (σ.semiInvariantGrading I θ)).affineOpens)
    (g : Γ(Proj (σ.semiInvariantGrading I θ), U)) : AlgebraSheaf.InvertsOn A ι U g := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_isReductionSheaf H (isReductionSheaf_gradedSheaf H) hA
  exact invertsOn_of_iso φ hφ (invertsOn_gradedUnit (isGradedAlgebra_quantumPart H) U g)

end ShortProofs.QuiverSheaf

end

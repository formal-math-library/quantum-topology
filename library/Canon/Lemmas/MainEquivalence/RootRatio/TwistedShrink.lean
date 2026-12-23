import Canon.Lemmas.LanglandsTheory.DetRatio.LatticeShrink
import Canon.Lemmas.MainEquivalence.RootRatio.TwistedClasses

/-!
# Smaller lattices in a twisted bundle

For a larger exponent the twisted complex of a lattice is a subcomplex of that for a smaller one.
The classes of the first in the second are the sections on the disc between the two lattices, for
each bundle that contains them.

## Main definitions

* `MainEquivalence.RootRatio.twistedShrink`: the inclusion.
* `MainEquivalence.RootRatio.shrinkClasses`: its classes.

## Main results

* `MainEquivalence.RootRatio.exists_shrinkEquiv`, `MainEquivalence.RootRatio.exists_shrinkBasis`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open _root_.DetCohomology _root_.DetCohomology.Inclusion
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

/-- Elements of the kernel that a basis of the target completes to a basis of the source are a basis
of the kernel. -/
theorem exists_basis_ker {S P Q : Type*} [CommRing S] [AddCommGroup P] [AddCommGroup Q] [Module S P]
    [Module S Q] {φ : P →ₗ[S] Q} {m n : ℕ} (δ : Basis (Fin (m + n)) S P) (β : Basis (Fin n) S Q)
    (h : ∀ i, φ (δ (Fin.castAdd n i)) = 0) (h' : ∀ j, φ (δ (Fin.natAdd m j)) = β j) :
    ∃ γ : Basis (Fin m) S (LinearMap.ker φ), ∀ i, (γ i : P) = δ (Fin.castAdd n i) := by
  let w : Fin m → LinearMap.ker φ := fun i => ⟨δ (Fin.castAdd n i), h i⟩
  have hw : LinearIndependent S w := by
    refine LinearIndependent.of_comp (LinearMap.ker φ).subtype ?_
    exact δ.linearIndependent.comp _ (Fin.castAdd_injective m n)
  refine ⟨Basis.mk hw fun x _ => ?_, fun i => by rw [Basis.mk_apply]⟩
  have hx : φ x = 0 := x.2
  have e := δ.sum_repr x
  rw [Fin.sum_univ_add] at e
  have e' : ∀ j, δ.repr x (Fin.natAdd m j) = 0 := by
    have := congrArg φ e
    rw [hx, map_add, map_sum, map_sum] at this
    simp only [map_smul, h, h', smul_zero, Finset.sum_const_zero, zero_add] at this
    exact Fintype.linearIndependent_iff.1 β.linearIndependent _ this
  simp only [e', zero_smul, Finset.sum_const_zero, add_zero] at e
  have e'' : x = ∑ i, δ.repr x (Fin.castAdd n i) • w i := Subtype.ext
    (e.symm.trans (map_sum (LinearMap.ker φ).subtype
      (fun i => δ.repr x (Fin.castAdd n i) • w i) Finset.univ).symm)
  rw [e'']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S : Over (Spec (CommRingCat.of k))} [IsAffine S.left] {c : DiscSquare H (C ⊗ S)}
  {U₀ U₁ : C.left.affineOpens} {g : Γ(C.left, U₀.1 ⊓ U₁.1)} {T : DiscTwist c g} {E F : c.Side}
  {V : FDComod.{u, u} k H} {M M₂ M' M₂' : ℕ} {W : S.left.affineOpens}

/-- On a box, a value of the lattice and a section near it go together to their partners. -/
theorem sub_discValue_mem_image (hF : E.IsLattice F V M M') (U : C.left.affineOpens)
    (e : Γ(c.D.left, discOver c U.1)) (s : latticeBox c E V M W U)
    {n : Γ(E.Q.associatedBundle V, (discBase c W).1)}
    {n' : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    (hp : (n, n') ∈ partners E.d F.d V (discBase c W).1)
    (hs : (E.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) n -
          discValue E V e W.1 (s : Γ(bundle E V, box C.hom S U.1 W.1)) ∈
        E.image E V M₂ (discOpen c.isDiscAlong (boxOpen U W))) :
    (F.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) n' -
          discValue F V e W.1 (latticeMap hF U s) ∈
        E.image F V M₂ (discOpen c.isDiscAlong (boxOpen U W)) := by
  obtain ⟨x, hx, hxp⟩ := mem_discImage.1 hs
  rw [eq_of_mem_partners_self (Z := box C.hom S U.1 W.1) hxp] at hx
  refine mem_discImage.2 ⟨_, hx, ?_⟩
  have h₁ := partners_res V (c.j.left.preimage_mono (box_le_preimage U.1 W.1)) hp
  have h₂ := Submodule.smul_mem _ (resDisc c (discBox_le_discOver U.1 W.1) e)
    (partners_comparisonHom (m := E.m) (m' := F.m) (d := E.d) (d' := F.d) V c.comm E.comm
      F.comm (latticeMap_mem hF U s))
  have h := sub_mem h₁ h₂
  rw [Prod.smul_mk, Prod.mk_sub_mk] at h
  exact h

variable [IsSeparated C.hom] [(C ⊗ S).left.IsSeparated] (hcov : U₀.1 ⊔ U₁.1 = ⊤)

include hcov in
/-- The classes of pairs at two exponents are compatible. -/
theorem twistedClass_classFactor (hF : E.IsLattice F V M M') (hF₂ : E.IsLattice F V M₂ M₂')
    (h : M ≤ M₂)
    (x : Submodule.comap (twistedDiff (bundle F V) W.1 U₀.1 U₁.1 g)
      (LinearMap.range (twistedInclusion (W := W) hF₂ T hcov).i₁))
    (hx : x.1 ∈ Submodule.comap (twistedDiff (bundle F V) W.1 U₀.1 U₁.1 g)
      (LinearMap.range (twistedInclusion (W := W) hF T hcov).i₁)) :
    (twistedClasses T hcov hF).cls ⟨x.1, hx⟩ =
      classFactor E F V W h ((twistedClasses T hcov hF₂).cls x) := by
  obtain ⟨n, hn⟩ := exists_isTwistedClass T hcov hF₂ x
  show twistedClass T hcov hF _ = classFactor E F V W h (twistedClass T hcov hF₂ x)
  rw [twistedClass_eq T hcov hF₂ x hn, classFactor_classMk]
  exact twistedClass_eq T hcov hF ⟨x.1, hx⟩ ⟨image_anti h _ hn.1, image_anti h _ hn.2⟩

variable (V W E) in
include T hcov in
/-- The complex of the smaller lattice is included in that of the larger. -/
theorem exists_twistedShrink (h : M ≤ M₂) :
    ∃ J : Inclusion (twistedLatticeDiff E V M₂ W g) (twistedLatticeDiff E V M W g),
      J.i₀ = shrink₀ h ∧ J.i₁ = Submodule.inclusion (latticeBox_anti h (infOpen U₀ U₁)) := by
  have hE := isLattice_self E V M
  have hE₂ := isLattice_self E V M₂
  refine exists_inclusion_of_classes (twistedClasses (W := W) T hcov hE)
    (twistedClasses T hcov hE₂) (q := classFactor E E V W h) (shrink₀ h)
    (Submodule.inclusion (latticeBox_anti h _))
    (fun x => codRestrict_prodMap_inclusion (twistedDiff (bundle E V) W.1 U₀.1 U₁.1 g)
      (latticeBox_anti h U₀) (latticeBox_anti h U₁) (latticeBox_anti h (infOpen U₀ U₁)) _ _ x)
    (fun x => Prod.ext (latticeMap_inclusion hE hE₂ h U₀ x.1)
      (latticeMap_inclusion hE hE₂ h U₁ x.2))
    (fun x => latticeMap_inclusion hE hE₂ h (infOpen U₀ U₁) x) (surjective_classFactor h)
    fun x hx => twistedClass_classFactor hcov hE hE₂ h x hx

include hcov in
/-- A pair in the lattice whose class is that of a section has as partners a pair whose class is
that of the partner of the section. -/
theorem twistedClass_latticeMap (hF : E.IsLattice F V M M') (hF₂ : E.IsLattice F V M₂ M₂')
    (m : latticeBox c E V M W U₀ × latticeBox c E V M W U₁)
    (x : Submodule.comap (twistedDiff (bundle E V) W.1 U₀.1 U₁.1 g)
      (LinearMap.range (twistedInclusion (W := W) (isLattice_self E V M₂) T hcov).i₁))
    (x' : Submodule.comap (twistedDiff (bundle F V) W.1 U₀.1 U₁.1 g)
      (LinearMap.range (twistedInclusion (W := W) hF₂ T hcov).i₁))
    (hx : x.1 = (twistedInclusion (W := W) (isLattice_self E V M) T hcov).i₀ m)
    (hx' : x'.1 = (twistedInclusion (W := W) hF T hcov).i₀ m)
    {n : Γ(E.Q.associatedBundle V, (discBase c W).1)}
    {n' : Γ(F.Q.associatedBundle V, (discBase c W).1)}
    (hp : (n, n') ∈ partners E.d F.d V (discBase c W).1)
    (ha : (twistedClasses T hcov (isLattice_self E V M₂)).cls x = classMk c E E V M₂ W n) :
    (twistedClasses T hcov hF₂).cls x' = classMk c E F V M₂ W n' := by
  obtain ⟨n₀, hn₀⟩ := exists_isTwistedClass T hcov (isLattice_self E V M₂) x
  have ha' : twistedClass T hcov (isLattice_self E V M₂) x = classMk c E E V M₂ W n := ha
  rw [twistedClass_eq T hcov (isLattice_self E V M₂) x hn₀, eq_comm, ← sub_eq_zero, ← map_sub,
    classMk_eq_zero] at ha'
  refine twistedClass_eq T hcov hF₂ x' ⟨?_, ?_⟩
  · rw [hx']
    refine sub_discValue_mem_image hF U₀ T.unit₀ m.1 hp ?_
    have h := add_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₀ W))
      (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) ha') hn₀.1
    rw [res_sub, hx, sub_add_sub_cancel] at h
    rw [← latticeMap_eq (isLattice_self E V M) (s := m.1) rfl]
    exact h
  · rw [hx']
    refine sub_discValue_mem_image hF U₁ T.unit₁ m.2 hp ?_
    have h := add_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₁ W))
      (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) ha') hn₀.2
    rw [res_sub, hx, sub_add_sub_cancel] at h
    rw [← latticeMap_eq (isLattice_self E V M) (s := m.2) rfl]
    exact h

section Kernel

variable (T V W E) (h : M ≤ M₂)

/-- The inclusion of the complex of the smaller lattice in that of the larger. -/
def twistedShrink : Inclusion (twistedLatticeDiff E V M₂ W g) (twistedLatticeDiff E V M W g) :=
  (exists_twistedShrink (T := T) E V W hcov h).choose

theorem i₀_twistedShrink : (twistedShrink T E V W hcov h).i₀ = shrink₀ h :=
  (exists_twistedShrink (T := T) E V W hcov h).choose_spec.1

theorem i₁_twistedShrink : (twistedShrink T E V W hcov h).i₁ =
    Submodule.inclusion (latticeBox_anti h (infOpen U₀ U₁)) :=
  (exists_twistedShrink (T := T) E V W hcov h).choose_spec.2

variable {V W E}

/-- It is the inclusion for a second bundle, too. -/
theorem twistedInclusion₀_twistedShrink (hF : E.IsLattice F V M M') (hF₂ : E.IsLattice F V M₂ M₂')
    (x) : (twistedInclusion (W := W) hF₂ T hcov).i₀ x =
      (twistedInclusion (W := W) hF T hcov).i₀ ((twistedShrink T E V W hcov h).i₀ x) := by
  rw [i₀_twistedShrink]
  exact Prod.ext (latticeMap_inclusion hF hF₂ h U₀ x.1) (latticeMap_inclusion hF hF₂ h U₁ x.2)

theorem twistedInclusion₁_twistedShrink (hF : E.IsLattice F V M M') (hF₂ : E.IsLattice F V M₂ M₂')
    (x) : (twistedInclusion (W := W) hF₂ T hcov).i₁ x =
      (twistedInclusion (W := W) hF T hcov).i₁ ((twistedShrink T E V W hcov h).i₁ x) := by
  rw [i₁_twistedShrink]
  exact latticeMap_inclusion hF hF₂ h (infOpen U₀ U₁) x

/-- Its classes in a second bundle. -/
def shrinkClasses (hF : E.IsLattice F V M M') (hF₂ : E.IsLattice F V M₂ M₂') :
    (twistedShrink T E V W hcov h).Classes (LinearMap.ker (classFactor E F V W h)) :=
  kerClasses (twistedClasses T hcov hF) (twistedClasses T hcov hF₂)
    (twistedInclusion₀_twistedShrink T hcov h hF hF₂)
    (twistedInclusion₁_twistedShrink T hcov h hF hF₂) (twistedClass_classFactor hcov hF hF₂ h)

/-- The classes in a second bundle are those in the first, a section going to its partner. -/
theorem exists_shrinkEquiv (hF : E.IsLattice F V M M') (hF₂ : E.IsLattice F V M₂ M₂') :
    ∃ ε : LinearMap.ker (classFactor E E V W h) ≃ₗ[Γ(S.left, W.1)]
        LinearMap.ker (classFactor E F V W h),
      (∀ x, (shrinkClasses T hcov h hF hF₂).cls x =
        ε ((shrinkClasses T hcov h (isLattice_self E V M) (isLattice_self E V M₂)).cls x)) ∧
      ∀ (n : Γ(E.Q.associatedBundle V, (discBase c W).1))
        (n' : Γ(F.Q.associatedBundle V, (discBase c W).1))
        (a : LinearMap.ker (classFactor E E V W h)),
        (n, n') ∈ partners E.d F.d V (discBase c W).1 →
          (a : ClassModule c E E V M₂ W) = classMk c E E V M₂ W n →
            (ε a : ClassModule c E F V M₂ W) = classMk c E F V M₂ W n' := by
  obtain ⟨ε, hε⟩ := exists_classesEquiv
    (shrinkClasses (W := W) T hcov h (isLattice_self E V M) (isLattice_self E V M₂))
    (shrinkClasses T hcov h hF hF₂)
  refine ⟨ε, hε, fun n n' a hp ha => ?_⟩
  obtain ⟨m, rfl⟩ := (shrinkClasses (W := W) T hcov h (isLattice_self E V M)
    (isLattice_self E V M₂)).surjective a
  rw [← hε m]
  exact twistedClass_latticeMap hcov hF hF₂ _
    ⟨_, map_mem_comap (twistedInclusion₁_twistedShrink T hcov h (isLattice_self E V M)
      (isLattice_self E V M₂)) m⟩
    ⟨_, map_mem_comap (twistedInclusion₁_twistedShrink T hcov h hF hF₂) m⟩ rfl rfl hp ha

variable {hF : E.IsLattice F V M M'} {hF₂ : E.IsLattice F V M₂ M₂'} {m p : ℕ}
  {β : Basis (Fin p) Γ(S.left, W.1) (ClassModule c E F V M W)}
  {δ : Basis (Fin (m + p)) Γ(S.left, W.1) (ClassModule c E F V M₂ W)}
  {n : Fin m → Γ(E.Q.associatedBundle V, (discBase c W).1)}
  {n' : Fin m → Γ(F.Q.associatedBundle V, (discBase c W).1)}
  (hp : ∀ i, (n i, n' i) ∈ partners E.d F.d V (discBase c W).1)
  (hn : ∀ i, classFactor E E V W h (classMk c E E V M₂ W (n i)) = 0)
  (hδ : ∀ i, δ (Fin.castAdd p i) = classMk c E F V M₂ W (n' i))
  (hδβ : ∀ j, classFactor E F V W h (δ (Fin.natAdd m j)) = β j)

include T hcov hF hF₂ hp hn hδ hδβ in
/-- The sections between the lattices are a basis of the larger modulo the smaller. -/
theorem exists_shrinkBasis :
    ∃ γ : Basis (Fin m) Γ(S.left, W.1) (LinearMap.ker (classFactor E E V W h)),
      ∀ i, (γ i : ClassModule c E E V M₂ W) = classMk c E E V M₂ W (n i) := by
  obtain ⟨ε, -, hε⟩ := exists_shrinkEquiv (W := W) T hcov h hF hF₂
  have e : ∀ i, (ε ⟨_, hn i⟩ : ClassModule c E F V M₂ W) = δ (Fin.castAdd p i) := fun i =>
    (hε (n i) (n' i) ⟨_, hn i⟩ (hp i) rfl).trans (hδ i).symm
  obtain ⟨γ, hγ⟩ := exists_basis_ker δ β (fun i => e i ▸ (ε ⟨_, hn i⟩).2) hδβ
  refine ⟨γ.map ε.symm, fun i => ?_⟩
  rw [Basis.map_apply, show γ i = ε ⟨_, hn i⟩ from Subtype.ext ((hγ i).trans (e i).symm),
    LinearEquiv.symm_apply_apply]

end Kernel

end MainEquivalence.RootRatio

end

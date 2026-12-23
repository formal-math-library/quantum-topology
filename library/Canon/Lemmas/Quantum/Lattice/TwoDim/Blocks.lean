/-
Automorphisms preserving the algebra of a block of sites, and on-site actions on blocks.
-/
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut

/-!
# Blocks of sites

The automorphisms that map the algebra of a block onto itself form a group, which holds those
supported inside or outside the block; preserving two blocks they preserve their union, and two
automorphisms equal on two blocks are equal on their union.  An on-site action on a set of sites
preserves every block and acts on it only through the sites that the set shares with it.

## Main definitions

* `Quantum.Lattice.IsQuasiLocalAlgebra.blockPreserving`: the group of a block.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.IsOnSiteAction.apply_eq_of_inter`.
-/

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)

/-- The automorphisms mapping the algebra of `P` onto itself. -/
def blockPreserving (hι : IsQuasiLocalAlgebra d ι) (P : Set V) : Subgroup (A ≃⋆ₐ[ℂ] A) where
  carrier := {f | ∀ a ∈ hι.regionAlgebra P, f a ∈ hι.regionAlgebra P ∧
    f.symm a ∈ hι.regionAlgebra P}
  one_mem' := fun _ ha => ⟨ha, ha⟩
  mul_mem' := fun hf hg a ha => ⟨(hf _ (hg a ha).1).1, (hg _ (hf a ha).2).2⟩
  inv_mem' := fun hf a ha => ⟨(hf a ha).2, (hf a ha).1⟩

variable {P Q S : Set V} {f g : A ≃⋆ₐ[ℂ] A}
include hι

/-- An automorphism preserving all regions preserves each block. -/
theorem mem_blockPreserving_of_regionPreserving (hf : f ∈ hι.regionPreserving) (P : Set V) :
    f ∈ hι.blockPreserving P :=
  hf P

/-- An automorphism supported inside a block preserves it. -/
theorem mem_blockPreserving_of_subset (hf : f ∈ hι.supportedAut S) (h : S ⊆ P) :
    f ∈ hι.blockPreserving P :=
  fun _ ha => ⟨hι.apply_mem_of_subset hf h ha,
    hι.apply_mem_of_subset ((hι.supportedAut S).inv_mem hf) h ha⟩

/-- An automorphism supported outside a block preserves it. -/
theorem mem_blockPreserving_of_disjoint (hf : f ∈ hι.supportedAut S) (h : Disjoint S P) :
    f ∈ hι.blockPreserving P :=
  fun a ha => by
    have h1 := hι.apply_eq_self_of_disjoint hf h ha
    have h2 := hι.apply_eq_self_of_disjoint ((hι.supportedAut S).inv_mem hf) h ha
    exact ⟨h1.symm ▸ ha, (show f.symm a = a from h2).symm ▸ ha⟩

/-- A star homomorphism maps the algebra of a union into an algebra that holds the images of the
algebras of both parts. -/
theorem apply_mem_union (φ : A →⋆ₐ[ℂ] A) (hP : ∀ a ∈ hι.regionAlgebra P, φ a ∈ hι.regionAlgebra S)
    (hQ : ∀ a ∈ hι.regionAlgebra Q, φ a ∈ hι.regionAlgebra S) {a : A}
    (ha : a ∈ hι.regionAlgebra (P ∪ Q)) : φ a ∈ hι.regionAlgebra S := by
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le φ a
  refine hι.regionAlgebra_le (C := (hι.regionAlgebra S).comap φ)
    ((hι.isClosed_regionAlgebra S).preimage hc) (fun X hX b =>
      hι.apply_mem_of_parts (C := (hι.regionAlgebra S).comap φ) P X
        (fun Y _ hY c => hP _ (hι.apply_mem_regionAlgebra hY c))
        (fun Y hYX hY c => hQ _ (hι.apply_mem_regionAlgebra
          (fun y hy => (hX (hYX hy)).resolve_left (hY y hy)) c)) b) ha

/-- An automorphism preserving two blocks preserves their union. -/
theorem mem_blockPreserving_union (hP : f ∈ hι.blockPreserving P)
    (hQ : f ∈ hι.blockPreserving Q) : f ∈ hι.blockPreserving (P ∪ Q) :=
  fun _ ha =>
    ⟨hι.apply_mem_union (f : A →⋆ₐ[ℂ] A)
      (fun b hb => hι.regionAlgebra_mono Set.subset_union_left (hP b hb).1)
      (fun b hb => hι.regionAlgebra_mono Set.subset_union_right (hQ b hb).1) ha,
    hι.apply_mem_union (f.symm : A →⋆ₐ[ℂ] A)
      (fun b hb => hι.regionAlgebra_mono Set.subset_union_left (hP b hb).2)
      (fun b hb => hι.regionAlgebra_mono Set.subset_union_right (hQ b hb).2) ha⟩

/-- Homomorphisms equal on two blocks are equal on their union. -/
theorem apply_eq_union {B : Type*} [CStarAlgebra B] (φ ψ : A →⋆ₐ[ℂ] B)
    (hP : ∀ a ∈ hι.regionAlgebra P, φ a = ψ a) (hQ : ∀ a ∈ hι.regionAlgebra Q, φ a = ψ a) {a : A}
    (ha : a ∈ hι.regionAlgebra (P ∪ Q)) : φ a = ψ a := by
  have hc : ∀ χ : A →⋆ₐ[ℂ] B, Continuous χ := fun χ =>
    AddMonoidHomClass.continuous_of_bound χ 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le χ a
  exact hι.regionAlgebra_le (C := StarAlgHom.equalizer φ ψ) (isClosed_eq (hc φ) (hc ψ))
    (fun X hX b => hι.apply_mem_of_parts (C := StarAlgHom.equalizer φ ψ) P X
      (fun Y _ hY c => hP _ (hι.apply_mem_regionAlgebra hY c))
      (fun Y hYX hY c => hQ _ (hι.apply_mem_regionAlgebra
        (fun y hy => (hX (hYX hy)).resolve_left (hY y hy)) c)) b) ha

omit hι

section OnSite

variable {n : ℕ} {κ : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hκ : IsQuasiLocalAlgebra (fun _ => n) κ} {G : Type*} [Group G]
  {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Γ Γ' : Set V} {β β' : G → A ≃⋆ₐ[ℂ] A}

/-- An on-site action as a homomorphism. -/
def IsOnSiteAction.toMonoidHom (hβ : hκ.IsOnSiteAction U Γ β) : G →* (A ≃⋆ₐ[ℂ] A) :=
  MonoidHom.mk' β fun g h => StarAlgEquiv.ext fun a => (hβ.apply_apply g h a).symm

/-- An on-site action preserves every region. -/
theorem IsOnSiteAction.mem_regionPreserving (hβ : hκ.IsOnSiteAction U Γ β) (g : G) :
    β g ∈ hκ.regionPreserving := fun P a ha => by
  refine ⟨(hβ.image_regionAlgebra g P).subset ⟨a, ha, rfl⟩, ?_⟩
  obtain ⟨b, hb, rfl⟩ := (hβ.image_regionAlgebra g P).symm.subset ha
  rwa [StarAlgEquiv.symm_apply_apply]

/-- **An on-site action acts on a block through the sites shared with it.** -/
theorem IsOnSiteAction.apply_eq_of_inter (hβ : hκ.IsOnSiteAction U Γ β)
    (hβ' : hκ.IsOnSiteAction U Γ' β') {P : Set V} (h : Γ ∩ P = Γ' ∩ P) (g : G) {a : A}
    (ha : a ∈ hκ.regionAlgebra P) : β g a = β' g a := by
  classical
  have hc : ∀ χ : A ≃⋆ₐ[ℂ] A, Continuous (χ : A →⋆ₐ[ℂ] A) := fun χ =>
    AddMonoidHomClass.continuous_of_bound (χ : A →⋆ₐ[ℂ] A) 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le (χ : A →⋆ₐ[ℂ] A) a
  refine hκ.regionAlgebra_le
    (C := StarAlgHom.equalizer (β g : A →⋆ₐ[ℂ] A) (β' g : A →⋆ₐ[ℂ] A))
    (isClosed_eq (hc _) (hc _)) (fun X hX b => ?_) ha
  show β g (κ X b) = β' g (κ X b)
  rw [hβ, hβ']
  have hx : ∀ x : X, ((x : V) ∈ Γ) = ((x : V) ∈ Γ') := fun x =>
    propext ⟨fun hx => (h.subset ⟨hx, hX x.2⟩).1, fun hx => (h.symm.subset ⟨hx, hX x.2⟩).1⟩
  simp only [hx]

/-- An on-site action fixes the blocks that avoid its sites. -/
theorem IsOnSiteAction.apply_eq_self (hβ : hκ.IsOnSiteAction U Γ β) {P : Set V}
    (h : Disjoint Γ P) (g : G) {a : A} (ha : a ∈ hκ.regionAlgebra P) : β g a = a := by
  classical
  have hc : Continuous (β g : A →⋆ₐ[ℂ] A) :=
    AddMonoidHomClass.continuous_of_bound (β g : A →⋆ₐ[ℂ] A) 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le (β g : A →⋆ₐ[ℂ] A) a
  refine hκ.regionAlgebra_le
    (C := StarAlgHom.equalizer (β g : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A))
    (isClosed_eq hc continuous_id) (fun X hX b => ?_) ha
  show β g (κ X b) = κ X b
  rw [hβ]
  have hx : ∀ x : X, (x : V) ∉ Γ := fun x hx => Set.disjoint_left.1 h hx (hX x.2)
  simp only [hx, if_false, productOp_one, one_mul, star_one, mul_one]

/-- An on-site action is supported in its sites. -/
theorem IsOnSiteAction.mem_supportedAut (hβ : hκ.IsOnSiteAction U Γ β) (g : G) :
    β g ∈ hκ.supportedAut Γ :=
  hκ.mem_supportedAut_of_regionPreserving (hβ.mem_regionPreserving g)
    fun _ ha => hβ.apply_eq_self disjoint_compl_right g ha

end OnSite

end Quantum.Lattice.IsQuasiLocalAlgebra

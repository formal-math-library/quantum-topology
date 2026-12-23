/-
Homomorphisms out of the group of a graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Action

/-!
# Homomorphisms out of the group of a graph of groups

A homomorphism out of the group of a graph of groups is given by homomorphisms on the vertex
groups and values on the darts.  When these respect the gluings but not the spanning tree, the
values are conjugated by the products along the tree.  An endomorphism that conjugates each
vertex group and moves each dart between the conjugating elements at its ends is inner.

## Main results

* `LowDimensionalTopology.GraphGroup.exists_hom`, `LowDimensionalTopology.GraphGroup.exists_hom_conj`.
* `LowDimensionalTopology.GraphGroup.eq_conj_of_conj`, `LowDimensionalTopology.GraphGroup.bijective_of_conj`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type} (Γ : GraphGroup K V D)

variable {G : Type*} [_root_.Group G]

/-- A homomorphism is known on the vertex groups and the darts. -/
theorem hom_ext {φ ψ : Γ.Group →* G} (hv : ∀ v a, φ (Γ.vert v a) = ψ (Γ.vert v a))
    (hd : ∀ d, φ (Γ.dart d) = ψ (Γ.dart d)) : φ = ψ :=
  PresentedGroup.ext fun x => x.rec (fun p => hv p.1 p.2) hd

/-- The vertex groups and the darts generate the group of the graph. -/
theorem generated_by (H : Subgroup Γ.Group) (hv : ∀ v a, Γ.vert v a ∈ H)
    (hd : ∀ d, Γ.dart d ∈ H) (g : Γ.Group) : g ∈ H :=
  PresentedGroup.generated_by _ H (fun x => x.rec (fun p => hv p.1 p.2) hd) g

/-- **The universal property.** -/
theorem exists_hom (ρ : ∀ v, Γ.grp v →* G) (x : D → G) (hrev : ∀ d, x d * x (Γ.rev d) = 1)
    (hglue : ∀ d a (ha : a ∈ Γ.edge d), ρ (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * x d =
      x d * ρ (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩)
    (htree : ∀ v h, x (Γ.parent v h) = 1) :
    ∃ φ : Γ.Group →* G, (∀ v a, φ (Γ.vert v a) = ρ v a) ∧ ∀ d, φ (Γ.dart d) = x d := by
  have key : ∀ r ∈ Γ.relations, FreeGroup.lift (Sum.elim (fun p => ρ p.1 p.2) x) r = 1 := by
    rintro r (((⟨v, a, b, rfl⟩ | ⟨d, rfl⟩) | ⟨d, a, ha, rfl⟩) | ⟨v, h, rfl⟩)
    · simp
    · simpa using hrev d
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
      rw [hglue d a ha, mul_inv_cancel]
    · simpa using htree v h
  exact ⟨PresentedGroup.toGroup key, fun v a => PresentedGroup.toGroup.of key,
    fun d => PresentedGroup.toGroup.of key⟩

/-- Products along the spanning tree. -/
theorem exists_treeProduct (x : D → G) :
    ∃ P : V → G, P Γ.root = 1 ∧ ∀ v h, P v = P (Γ.src (Γ.parent v h)) * x (Γ.parent v h) := by
  classical
  refine ⟨(measure Γ.rank).wf.fix fun v ih => if h : v = Γ.root then 1 else
    ih (Γ.src (Γ.parent v h)) (Γ.rank_parent v h) * x (Γ.parent v h), ?_, fun v h => ?_⟩
  · rw [WellFounded.fix_eq]; exact dif_pos rfl
  · rw [WellFounded.fix_eq]; exact dif_neg h

/-- The end of the dart of the tree at a vertex is the vertex. -/
theorem tgt_parent (v : V) (h : v ≠ Γ.root) : Γ.tgt (Γ.parent v h) = v := Γ.src_rev_parent v h

/-- **Homomorphisms that respect the gluings only.** -/
theorem exists_hom_conj (ρ : ∀ v, Γ.grp v →* G) (x : D → G)
    (hrev : ∀ d, x d * x (Γ.rev d) = 1)
    (hglue : ∀ d a (ha : a ∈ Γ.edge d), ρ (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * x d =
      x d * ρ (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩) :
    ∃ (φ : Γ.Group →* G) (P : V → G), P Γ.root = 1 ∧
      (∀ v a, φ (Γ.vert v a) = P v * ρ v a * (P v)⁻¹) ∧
      ∀ d, φ (Γ.dart d) = P (Γ.src d) * x d * (P (Γ.tgt d))⁻¹ := by
  obtain ⟨P, h0, hP⟩ := Γ.exists_treeProduct x
  obtain ⟨φ, hv, hd⟩ := Γ.exists_hom (fun v => (MulAut.conj (P v)).toMonoidHom.comp (ρ v))
    (fun d => P (Γ.src d) * x d * (P (Γ.tgt d))⁻¹) (fun d => by
      have e : x (Γ.rev d) = (x d)⁻¹ := eq_inv_of_mul_eq_one_right (hrev d)
      rw [Γ.tgt_rev, Γ.src_rev, e]
      group)
    (fun d a ha => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      calc P (Γ.src d) * ρ _ ⟨a, Γ.edge_le d ha⟩ * (P (Γ.src d))⁻¹ *
            (P (Γ.src d) * x d * (P (Γ.tgt d))⁻¹)
          = P (Γ.src d) * (ρ _ ⟨a, Γ.edge_le d ha⟩ * x d) * (P (Γ.tgt d))⁻¹ := by group
        _ = _ := by rw [hglue d a ha]; group)
    (fun v h => by rw [Γ.tgt_parent, ← hP v h, mul_inv_cancel])
  exact ⟨φ, P, h0, hv, hd⟩

/-- **An endomorphism that conjugates piece by piece is inner.** -/
theorem eq_conj_of_conj (χ : Γ.Group →* Γ.Group) (R : V → Γ.Group)
    (hv : ∀ v a, χ (Γ.vert v a) = R v * Γ.vert v a * (R v)⁻¹)
    (hd : ∀ d, χ (Γ.dart d) = R (Γ.src d) * Γ.dart d * (R (Γ.tgt d))⁻¹) :
    χ = (MulAut.conj (R Γ.root)).toMonoidHom := by
  have hconst : ∀ n v, Γ.rank v = n → R v = R Γ.root := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn
      by_cases h : v = Γ.root
      · rw [h]
      · have e := hd (Γ.parent v h)
        rw [Γ.dart_parent, map_one, mul_one, Γ.tgt_parent] at e
        rw [← ih _ (hn ▸ Γ.rank_parent v h) _ rfl]
        exact (mul_inv_eq_one.1 e.symm).symm
  have hR : ∀ v, R v = R Γ.root := fun v => hconst _ v rfl
  exact Γ.hom_ext (fun v a => by rw [hv, hR v]; rfl) fun d => by
      rw [hd, hR (Γ.src d), hR (Γ.tgt d)]; rfl

/-- Such an endomorphism is bijective. -/
theorem bijective_of_conj (χ : Γ.Group →* Γ.Group) (R : V → Γ.Group)
    (hv : ∀ v a, χ (Γ.vert v a) = R v * Γ.vert v a * (R v)⁻¹)
    (hd : ∀ d, χ (Γ.dart d) = R (Γ.src d) * Γ.dart d * (R (Γ.tgt d))⁻¹) :
    Function.Bijective χ := by
  rw [Γ.eq_conj_of_conj χ R hv hd]
  exact (MulAut.conj (R Γ.root)).bijective

end LowDimensionalTopology.GraphGroup

import Canon.Lemmas.AlgebraicGeometry.RationalPoints.ClosedPointsDimension
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.NoetherianSpace

/-!
# Points with closures of top dimension and irreducible components

A proper closed irreducible subset of an irreducible closed set of finite dimension has smaller
dimension. So if a space sits as the closed points of a locally closed subset of a Jacobson space
and its components have dimension at most `e`, the points whose closures cut out pieces of
dimension at least `e` inject into its components.

## Main results

* `IsIrreducible.eq_of_le_topologicalKrullDim`: no drop of dimension forces equality.
* `Topology.IsEmbedding.card_le_card_irreducibleComponents`: the count.
-/

open Set Topology TopologicalSpace

universe u v

variable {T : Type u} [TopologicalSpace T]

/-- A space seen inside an irreducible closed set has height at least its dimension. -/
theorem TopologicalSpace.IrreducibleCloseds.topologicalKrullDim_le_height
    (D : IrreducibleCloseds T) :
    topologicalKrullDim ↥(D : Set T) ≤ Order.height D := by
  rw [Order.height_eq_krullDim_Iic]
  refine Order.krullDim_le_of_strictMono
    (fun W => ⟨W.map Subtype.val continuous_subtype_val, closure_minimal ?_ D.isClosed⟩)
    fun W W' h => IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal h
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- An irreducible closed set has dimension at least its height. -/
theorem TopologicalSpace.IrreducibleCloseds.height_le_topologicalKrullDim
    (C : IrreducibleCloseds T) :
    (Order.height C : WithBot ℕ∞) ≤ topologicalKrullDim ↥(C : Set T) := by
  rw [Order.height_eq_krullDim_Iic]
  have hirr : ∀ W : Iic C, IsIrreducible (Subtype.val ⁻¹' (W.1 : Set T) : Set ↥(C : Set T)) := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx⟩ := W.isIrreducible.nonempty
    refine ⟨⟨⟨x, hW hx⟩, hx⟩, ?_⟩
    rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
    obtain ⟨c, hc, hcU, hcV⟩ := W.isIrreducible.2 U V hU hV ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
    exact ⟨⟨c, hW hc⟩, hc, hcU, hcV⟩
  refine Order.krullDim_le_of_strictMono
    (fun W => ⟨_, hirr W, W.1.isClosed.preimage continuous_subtype_val⟩) fun W W' h => ?_
  refine lt_of_le_of_ne (fun x hx => h.le hx) fun he => h.ne ?_
  refine Subtype.ext (le_antisymm h.le fun x hx => ?_)
  exact (Set.ext_iff.1 (congrArg SetLike.coe he) ⟨x, W'.2 hx⟩).2 hx

/-- **An irreducible closed subset of full finite dimension is everything.** -/
theorem IsIrreducible.eq_of_le_topologicalKrullDim {D C : Set T} (hD : IsIrreducible D)
    (hDc : IsClosed D) (hC : IsIrreducible C) (hCc : IsClosed C) (hsub : D ⊆ C) {e : ℕ}
    (hDe : (e : WithBot ℕ∞) ≤ topologicalKrullDim D) (hCe : topologicalKrullDim C ≤ e) :
    D = C := by
  let D' : IrreducibleCloseds T := ⟨D, hD, hDc⟩
  let C' : IrreducibleCloseds T := ⟨C, hC, hCc⟩
  by_contra hne
  have hlt : D' < C' := lt_of_le_of_ne hsub fun h => hne (congrArg SetLike.coe h)
  have h₁ : (e : ℕ∞) ≤ Order.height D' :=
    WithBot.coe_le_coe.1 (hDe.trans D'.topologicalKrullDim_le_height)
  have h₂ : Order.height C' ≤ (e : ℕ∞) :=
    WithBot.coe_le_coe.1 (C'.height_le_topologicalKrullDim.trans hCe)
  have hfin : Order.height D' < ⊤ :=
    ((Order.height_mono hlt.le).trans h₂).trans_lt (ENat.natCast_lt_top e)
  exact absurd ((h₁.trans_lt (Order.height_strictMono hlt hfin)).trans_le h₂) (lt_irrefl _)

variable {α : Type v} [TopologicalSpace α] [JacobsonSpace α]

/-- A locally closed subset of a Jacobson space lies in the closure of its closed points. -/
theorem IsLocallyClosed.subset_closure_inter_closedPoints {Z : Set α} (hZ : IsLocallyClosed Z) :
    Z ⊆ closure (Z ∩ closedPoints α) := fun x hx => mem_closure_iff.2 fun U hU hxU => by
  obtain ⟨y, ⟨hyU, hyZ⟩, hy⟩ :=
    nonempty_inter_closedPoints (Z := U ∩ Z) ⟨x, hxU, hx⟩ (hU.isLocallyClosed.inter hZ)
  exact ⟨y, hyU, hyZ, hy⟩

/-- **Points with closures of top dimension inject into the components.** -/
theorem Topology.IsEmbedding.card_le_card_irreducibleComponents [T0Space α] [NoetherianSpace α]
    {f : T → α} (hf : IsEmbedding f) {A : Set α} (hA : IsLocallyClosed A)
    (hrange : range f = A ∩ closedPoints α) {e : ℕ}
    (hcomp : ∀ C ∈ irreducibleComponents T, topologicalKrullDim C ≤ e) (s : Finset α)
    (hs : ∀ η ∈ s, η ∈ A ∧ (e : WithBot ℕ∞) ≤ topologicalKrullDim ↥(A ∩ closure {η})) :
    s.card ≤ Nat.card (irreducibleComponents T) := by
  classical
  have := hf.isInducing.noetherianSpace
  have : Finite (irreducibleComponents T) := NoetherianSpace.finite_irreducibleComponents
  have hB : ∀ η ∈ s, closure (A ∩ closure {η} ∩ closedPoints α) = closure {η} := fun η hη => by
    refine subset_antisymm (closure_minimal (fun x hx => hx.1.2) isClosed_closure) ?_
    refine closure_minimal (singleton_subset_iff.2 ?_) isClosed_closure
    exact (hA.inter isClosed_closure.isLocallyClosed).subset_closure_inter_closedPoints
      ⟨(hs η hη).1, subset_closure rfl⟩
  have himage : ∀ η, f '' (f ⁻¹' closure {η}) = A ∩ closure {η} ∩ closedPoints α := fun η => by
    rw [image_preimage_eq_inter_range, hrange, inter_assoc, inter_left_comm]
  have hirr : ∀ η ∈ s, IsIrreducible (f ⁻¹' closure {η}) := fun η hη => by
    have hi : IsIrreducible (f '' (f ⁻¹' closure {η})) := by
      rw [himage, ← isIrreducible_iff_closure, hB η hη]
      exact isIrreducible_singleton.closure
    obtain ⟨_, x, hx, rfl⟩ := hi.nonempty
    refine ⟨⟨x, hx⟩, fun u v hu hv hu' hv' => ?_⟩
    obtain ⟨U, hU, rfl⟩ := hf.isInducing.isOpen_iff.1 hu
    obtain ⟨V, hV, rfl⟩ := hf.isInducing.isOpen_iff.1 hv
    obtain ⟨a, ha, haU⟩ := hu'
    obtain ⟨b, hb, hbV⟩ := hv'
    obtain ⟨_, ⟨c, hc, rfl⟩, hcU, hcV⟩ :=
      hi.2 U V hU hV ⟨f a, ⟨a, ha, rfl⟩, haU⟩ ⟨f b, ⟨b, hb, rfl⟩, hbV⟩
    exact ⟨c, hc, hcU, hcV⟩
  have hmem : ∀ η ∈ s, f ⁻¹' closure {η} ∈ irreducibleComponents T := fun η hη => by
    have hclosed := isClosed_closure.preimage hf.continuous (t := closure {η})
    obtain ⟨C, hC, hsub⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible _ (hirr η hη)
    refine (hirr η hη).eq_of_le_topologicalKrullDim hclosed hC.1
      (isClosed_of_mem_irreducibleComponents C hC) hsub ?_ (hcomp C hC) ▸ hC
    refine (hs η hη).2.trans_eq ?_
    rw [← JacobsonSpace.topologicalKrullDim_inter_closedPoints
      (hA.inter isClosed_closure.isLocallyClosed)]
    exact (himage η ▸ IsHomeomorph.topologicalKrullDim_eq _
      (hf.homeomorphImage (f ⁻¹' closure {η})).isHomeomorph).symm
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun η : s => ⟨_, hmem η η.2⟩) fun η η' h => ?_
  refine Subtype.ext (IsGenericPoint.eq (S := closure {(η : α)}) rfl ?_)
  have h' := congrArg (fun D => closure (f '' D)) (congrArg Subtype.val h)
  simp only [himage, hB _ η.2, hB _ η'.2] at h'
  exact h'.symm

import Canon.Other.Proofs.Lemmas.Knot.Flyping.TopCount

/-!
# The tree of regions of the upper sphere

For a noncrossing state of a spherical frame the regions of the upper sphere and the curves
between them form a tree, so every assignment of parities to the curves is the jump of a function
of the regions, and some region has one curve as boundary. Each region obeys Euler's formula.
-/

namespace Canon.Flyping

open Module

variable {C : Type*} {F : Frame C}

/-- A finite type is as large as the fibres of a map together. -/
theorem card_eq_sum_card_fiber {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b, Nat.card {a // f a = b} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

/-- A fibre over a sum is as large as the two fibres together. -/
theorem card_fiber_sumElim {α β γ : Type*} [Finite α] [Finite β] (f : α → γ) (g : β → γ)
    (c : γ) :
    Nat.card {x : α ⊕ β // Sum.elim f g x = c} =
      Nat.card {a // f a = c} + Nat.card {b // g b = c} := by
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

namespace State

variable (S : State F)

/-- A finite frame has finitely many regions. -/
instance [Finite C] : Finite S.TopRegion := Quotient.finite _

/-- Every region has a gap. -/
theorem regionAt_surjective : Function.Surjective S.regionAt := Quotient.exists_rep

/-- Along a curve a function of the regions jumps by the same amount. -/
theorem jump_eq_of_node_eq (r : S.TopRegion → ZMod 2) {x y : S.SideItem}
    (h : S.node x = S.node y) :
    r (S.regionAt (S.before x)) + r (S.regionAt (S.after x)) =
      r (S.regionAt (S.before y)) + r (S.regionAt (S.after y)) := by
  refine Setoid.eqvGen_le (s := Setoid.ker fun z =>
    r (S.regionAt (S.before z)) + r (S.regionAt (S.after z))) ?_ (S.node_eq_iff.1 h)
  rintro z w (rfl | rfl) <;> rw [Setoid.ker_def]
  · have h := S.regionAt_before_chord (S.chord z)
    rw [S.chord_chord] at h
    rw [S.regionAt_before_chord z, h, add_comm]
  · have h := S.regionAt_after (S.link z)
    rw [Marks.link_apply, Marks.link_apply, S.linkFun_linkFun] at h
    rw [S.regionAt_after z, Marks.link_apply, h, add_comm]

/-- The regions hang together across the curves. -/
theorem eq_of_forall_before_eq_after [Fintype C] (hF : F.IsSpherical) (r : S.TopRegion → ZMod 2)
    (h : ∀ x, r (S.regionAt (S.before x)) = r (S.regionAt (S.after x))) (T T' : S.TopRegion) :
    r T = r T' := by
  obtain ⟨g, rfl⟩ := S.regionAt_surjective T
  obtain ⟨g', rfl⟩ := S.regionAt_surjective T'
  exact S.eq_of_top_invariant hF (fun g => r (S.regionAt g))
    (fun _ _ h => congrArg r (S.regionAt_of_faceStep (.inl h)))
    (fun _ _ h => congrArg r (S.regionAt_of_holeStep (.inl h)))
    (fun p => h (.inl p)) (fun q => h (.inr q)) g g'

variable {S} in
/-- The jump across the curves of a function of the regions. -/
noncomputable def curveJump : (S.TopRegion → ZMod 2) →ₗ[ZMod 2] (S.TopNode → ZMod 2) where
  toFun r γ := r (S.regionAt (S.before (S.node_surjective γ).choose)) +
    r (S.regionAt (S.after (S.node_surjective γ).choose))
  map_add' r r' := by ext γ; simp; ring
  map_smul' c r := by ext γ; simp [mul_add]

/-- The jump at a curve is the jump at each of its items. -/
theorem curveJump_node (r : S.TopRegion → ZMod 2) (x : S.SideItem) :
    curveJump r (S.node x) = r (S.regionAt (S.before x)) + r (S.regionAt (S.after x)) :=
  S.jump_eq_of_node_eq r (S.node_surjective (S.node x)).choose_spec

variable [Fintype C]

/-- Summed over the regions the cells exceed the gaps by two and twice the curves. -/
theorem sum_card_faces_add_card_vertices (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    [Fintype S.TopRegion] :
    ∑ T, (Nat.card {l // S.faceRegion l = T} + Nat.card {v // S.vertexRegion v = T}) =
      Nat.card S.Gap + 2 + 2 * Nat.card S.TopNode := by
  have : Finite S.Vertex := Finite.of_surjective _ S.vertex_surjective
  rw [Finset.sum_add_distrib, ← card_eq_sum_card_fiber, ← card_eq_sum_card_fiber, Nat.card_sum,
    S.card_curveSide, Nat.card_eq_fintype_card (α := S.Seam), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool]
  have := S.card_vertex_add_card_seam hF hS
  omega

/-- Only the constants jump across no curve. -/
theorem finrank_ker_curveJump_le (hF : F.IsSpherical) :
    finrank (ZMod 2) (LinearMap.ker (curveJump (S := S))) ≤ 1 := by
  classical
  let := Fintype.ofFinite S.TopRegion
  rcases isEmpty_or_nonempty S.TopRegion with hR | ⟨⟨T₀⟩⟩
  · refine le_trans (Submodule.finrank_le _) ?_
    simp
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.proj T₀).comp (LinearMap.ker (curveJump (S := S))).subtype) ?_).trans
    (Module.finrank_self _).le
  rintro ⟨r, hr⟩ ⟨r', hr'⟩ (h : r T₀ = r' T₀)
  have hd : ∀ x, (r - r') (S.regionAt (S.before x)) = (r - r') (S.regionAt (S.after x)) :=
    fun x => by
      rw [← sub_eq_zero, CharTwo.sub_eq_add, ← S.curveJump_node, map_sub,
        LinearMap.mem_ker.1 hr, LinearMap.mem_ker.1 hr', sub_zero]
      rfl
  refine Subtype.ext (funext fun T => sub_eq_zero.1 ?_)
  exact (S.eq_of_forall_before_eq_after hF _ hd T T₀).trans (sub_eq_zero.2 h)

/-- The regions and the curves form a tree. -/
theorem card_topRegion_eq (hF : F.IsSpherical) (hS : S.IsNonCrossing) :
    Nat.card S.TopRegion = Nat.card S.TopNode + 1 := by
  classical
  let := Fintype.ofFinite S.TopRegion
  let := Fintype.ofFinite S.TopNode
  refine le_antisymm ?_ ?_
  · have hker := S.finrank_ker_curveJump_le hF
    have h := LinearMap.finrank_range_add_finrank_ker (curveJump (S := S))
    have hrange := Submodule.finrank_le (LinearMap.range (curveJump (S := S)))
    rw [finrank_fintype_fun_eq_card] at h hrange
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  · have h := Finset.sum_le_sum (s := Finset.univ)
      fun T (_ : T ∈ Finset.univ) => S.card_faces_add_card_vertices_le T
    rw [S.sum_card_faces_add_card_vertices hF hS, Finset.sum_add_distrib,
      ← card_eq_sum_card_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card] at h
    omega

/-- Any parities of the curves are the jumps of a function of the regions. -/
theorem exists_jump_eq (hF : F.IsSpherical) (hS : S.IsNonCrossing) (t : S.TopNode → ZMod 2) :
    ∃ r : S.TopRegion → ZMod 2,
      ∀ x, r (S.regionAt (S.before x)) + r (S.regionAt (S.after x)) = t (S.node x) := by
  classical
  let := Fintype.ofFinite S.TopRegion
  let := Fintype.ofFinite S.TopNode
  have hcard := S.card_topRegion_eq hF hS
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hker := S.finrank_ker_curveJump_le hF
  have h := LinearMap.finrank_range_add_finrank_ker (curveJump (S := S))
  have hrange := Submodule.finrank_le (LinearMap.range (curveJump (S := S)))
  rw [finrank_fintype_fun_eq_card] at h hrange
  have htop : LinearMap.range (curveJump (S := S)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega)
  obtain ⟨r, hr⟩ := LinearMap.range_eq_top.1 htop t
  exact ⟨r, fun x => by rw [← hr, S.curveJump_node]⟩

/-- The two sides of a curve lie in different regions. -/
theorem regionAt_before_ne_after (hF : F.IsSpherical) (hS : S.IsNonCrossing) (x : S.SideItem) :
    S.regionAt (S.before x) ≠ S.regionAt (S.after x) := by
  obtain ⟨r, hr⟩ := S.exists_jump_eq hF hS fun _ => 1
  intro h
  have := hr x
  rw [h, CharTwo.add_self_eq_zero] at this
  exact zero_ne_one this

/-- Euler's formula on each region. -/
theorem card_faces_add_card_vertices_eq (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    (T : S.TopRegion) :
    Nat.card {l // S.faceRegion l = T} + Nat.card {v // S.vertexRegion v = T} =
      Nat.card {g // S.regionAt g = T} + 2 := by
  classical
  let := Fintype.ofFinite S.TopRegion
  refine (Finset.sum_eq_sum_iff_of_le fun T (_ : T ∈ Finset.univ) =>
    S.card_faces_add_card_vertices_le T).1 ?_ T (Finset.mem_univ T)
  rw [S.sum_card_faces_add_card_vertices hF hS, Finset.sum_add_distrib, ← card_eq_sum_card_fiber,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    S.card_topRegion_eq hF hS]
  ring

end State

end Canon.Flyping

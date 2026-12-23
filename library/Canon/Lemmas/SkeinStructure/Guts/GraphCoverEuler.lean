/-
The Euler characteristic of a space covered along a finite graph, and of its finite coverings.
-/
import Canon.Lemmas.SingularHomology.EulerBranchedCover
import Canon.Lemmas.SingularHomology.EulerParts
import Mathlib.Topology.Homotopy.Lifting

/-!
# Euler characteristics along graphs

A space covered by open pieces, one for each vertex of a finite graph without loops, which meet
only in disjoint open gates, one for each edge, has the Euler characteristic of the graph when
pieces and gates are contractible; a finite covering of it has that many times as much. A covering
of a strong deformation retract is homotopy equivalent to its pullback.

## Main results

* `SkeinStructure.GraphEuler.exists_eulerCharacteristic_eq`
* `SkeinStructure.GraphEuler.exists_eulerCharacteristic_covering`
* `SkeinStructure.GraphEuler.nonempty_homotopyEquiv_pullback`
-/

open Set Topology AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.GraphEuler

variable {X : Type} [TopologicalSpace X]

/-- A space covered along a finite graph without loops by pieces and gates of Euler characteristic
`k` has `k` times the number of vertices less the number of edges. -/
theorem exists_eulerCharacteristic_eq {V E : Type*} [Fintype V] [Fintype E] {k : ℤ} {N : ℕ}
    {piece : V → Set X} {gate : E → Set X} {src tgt : E → V}
    (hopen : ∀ v, IsOpen (piece v)) (hgopen : ∀ e, IsOpen (gate e))
    (hpiece : ∀ v, IsHomologyFinite ↥(piece v) N ∧ eulerCharacteristic ↥(piece v) = k)
    (hgate : ∀ e, IsHomologyFinite ↥(gate e) N ∧ eulerCharacteristic ↥(gate e) = k)
    (hcov : ∀ x, ∃ v, x ∈ piece v) (hloop : ∀ e, src e ≠ tgt e)
    (hsub : ∀ e, gate e ⊆ piece (src e) ∩ piece (tgt e))
    (hdisj : Pairwise fun e e' => Disjoint (gate e) (gate e'))
    (hmeet : ∀ i j x, i ≠ j → x ∈ piece i → x ∈ piece j →
      ∃ e, x ∈ gate e ∧ (src e = i ∧ tgt e = j ∨ src e = j ∧ tgt e = i)) :
    ∃ M, IsHomologyFinite X M ∧
      eulerCharacteristic X = k * ((Fintype.card V : ℤ) - Fintype.card E) := by
  classical
  suffices key : ∀ s : Finset V, ∃ M, IsHomologyFinite ↥(⋃ v ∈ s, piece v) M ∧
      eulerCharacteristic ↥(⋃ v ∈ s, piece v) =
        k * ((s.card : ℤ) - (Finset.univ.filter fun e => src e ∈ s ∧ tgt e ∈ s).card) by
    obtain ⟨M, h1, h2⟩ := key Finset.univ
    have hu : (⋃ v ∈ (Finset.univ : Finset V), piece v) = univ := eq_univ_of_forall fun x => by
      simpa using hcov x
    rw [hu] at h1 h2
    refine ⟨M, h1.of_homeomorph (Homeomorph.Set.univ X), ?_⟩
    rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X), h2]
    simp
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ v ∈ (∅ : Finset V), piece v) := by simp
    exact ⟨0, isHomologyFinite_of_isEmpty, by simp [eulerCharacteristic_of_isEmpty]⟩
  | @insert v s hvs ih =>
    obtain ⟨M, hMf, hMχ⟩ := ih
    -- the new piece meets the old ones in the gates between it and them
    set J : Finset E := Finset.univ.filter fun e =>
      src e = v ∧ tgt e ∈ s ∨ tgt e = v ∧ src e ∈ s with hJ
    have hinter : piece v ∩ (⋃ u ∈ s, piece u) = ⋃ e ∈ J, gate e := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, exists_prop, hJ, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hv, u, hu, hxu⟩
        obtain ⟨e, hxe, he⟩ := hmeet v u x (by rintro rfl; exact hvs hu) hv hxu
        refine ⟨e, ?_, hxe⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [Or.inl ⟨h1, h2.symm ▸ hu⟩, Or.inr ⟨h2, h1.symm ▸ hu⟩]
      · rintro ⟨e, (⟨h1, h2⟩ | ⟨h1, h2⟩), hxe⟩
        exacts [⟨h1 ▸ (hsub e hxe).1, _, h2, (hsub e hxe).2⟩,
          ⟨h1 ▸ (hsub e hxe).2, _, h2, (hsub e hxe).1⟩]
    obtain ⟨M', -, hIf, hIχ⟩ :=
      exists_isHomologyFinite_of_parts gate hgopen hdisj J fun e _ => (hgate e).1
    have hcard : (Finset.univ.filter fun e => src e ∈ insert v s ∧ tgt e ∈ insert v s).card =
        (Finset.univ.filter fun e => src e ∈ s ∧ tgt e ∈ s).card + J.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [hJ, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
          Finset.mem_insert]
        have := hloop e
        grind
      · rw [Finset.disjoint_left]
        intro e he he'
        simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
        rcases he' with ⟨h1, -⟩ | ⟨h1, -⟩
        exacts [hvs (h1 ▸ he.1), hvs (h1 ▸ he.2)]
    have hU : IsOpen (⋃ u ∈ s, piece u) := isOpen_biUnion fun u _ => hopen u
    obtain ⟨h1, h2⟩ := ((hpiece v).1.mono (le_max_left N (max M M'))).union_of_isOpen (hopen v) hU
      (hMf.mono ((le_max_left M M').trans (le_max_right N _)))
      (hinter.symm ▸ hIf.mono ((le_max_right M M').trans (le_max_right N _)))
    rw [Finset.set_biUnion_insert]
    refine ⟨_, h1, ?_⟩
    rw [h2, (hpiece v).2, hMχ, hinter, hIχ, Finset.sum_congr rfl fun e _ => (hgate e).2,
      Finset.sum_const, nsmul_eq_mul, Finset.card_insert_of_notMem hvs, hcard]
    push_cast
    ring

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} {k : ℕ}

/-- A finite covering of a contractible space has homology of finite type and as Euler
characteristic its number of sheets. -/
theorem isHomologyFinite_covering_of_contractible (hp : IsCoveringMap p) [ContractibleSpace X]
    (hk : ∀ x, Nat.card (p ⁻¹' {x}) = k) (hk0 : k ≠ 0) :
    IsHomologyFinite Y 1 ∧ eulerCharacteristic Y = k := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  let H' : C(I × Y, X) := ⟨fun a => H (a.1, p a.2), by
    have := hp.continuous
    fun_prop⟩
  have hH0 : ∀ e, H' (0, e) = p e := fun e => H.apply_zero _
  let L := hp.liftHomotopy H' (ContinuousMap.id Y) hH0
  have hL : ∀ a, p (L a) = H' a := congrFun (hp.liftHomotopy_lifts H' _ hH0)
  have hL0 : ∀ e, L (0, e) = e := hp.liftHomotopy_zero H' _ hH0
  have : DiscreteTopology (p ⁻¹' {x₀}) := (hp x₀).1
  have : Finite (p ⁻¹' {x₀}) := Nat.finite_of_card_ne_zero (by rw [hk]; exact hk0)
  let r : C(Y, (p ⁻¹' {x₀} : Set Y)) :=
    ⟨fun e => ⟨L (1, e), (hL _).trans (H.apply_one _)⟩, by fun_prop⟩
  have hconst : ∀ e t, r (L (t, e)) = r e := fun e t =>
    (PreconnectedSpace.constant inferInstance
      (f := fun s : I => r (L (s, e))) (by fun_prop) (x := t) (y := 0)).trans
      (congrArg r (hL0 e))
  have hsurj : Function.Surjective r := by
    intro y
    let γ : C(I, X) := ⟨fun t => H (unitInterval.symm t, x₀), by fun_prop⟩
    have hγ0 : γ 0 = p y.1 := by
      show H (unitInterval.symm 0, x₀) = p y.1
      rw [unitInterval.symm_zero, H.apply_one]
      exact y.2.symm
    let Γ := hp.liftPath γ y.1 hγ0
    have hΓ : ∀ t, p (Γ t) = γ t := congrFun (hp.liftPath_lifts γ y.1 hγ0)
    have hx : p (Γ 1) = x₀ := by
      rw [hΓ]
      show H (unitInterval.symm 1, x₀) = x₀
      rw [unitInterval.symm_one, H.apply_zero]
      rfl
    have heq : (fun t => L (t, Γ 1)) = fun t => Γ (unitInterval.symm t) :=
      hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => by
        show p (L (t, Γ 1)) = p (Γ (unitInterval.symm t))
        rw [hL, hΓ]
        show H (t, p (Γ 1)) = H (unitInterval.symm (unitInterval.symm t), x₀)
        rw [hx, unitInterval.symm_symm]) 0 (by rw [hL0, unitInterval.symm_zero])
    refine ⟨Γ 1, Subtype.ext ?_⟩
    show L (1, Γ 1) = y.1
    rw [congrFun heq 1, unitInterval.symm_one]
    exact hp.liftPath_zero γ y.1 hγ0
  rw [← hk x₀]
  refine isHomologyFinite_of_homotopyEquiv_discrete
    { toFun := r
      invFun := ⟨Subtype.val, continuous_subtype_val⟩
      left_inv := ContinuousMap.Homotopic.symm ⟨⟨L, hL0, fun e => rfl⟩⟩
      right_inv := ?_ }
  convert ContinuousMap.Homotopic.refl (ContinuousMap.id (p ⁻¹' {x₀} : Set Y)) using 1
  ext y
  obtain ⟨e, rfl⟩ := hsurj y
  exact congrArg Subtype.val (hconst e 1)

/-- A covering with `k` sheets of a space covered along a finite graph by contractible pieces and
gates has `k` times the number of vertices less the number of edges. -/
theorem exists_eulerCharacteristic_covering (hp : IsCoveringMap p)
    (hk : ∀ x, Nat.card (p ⁻¹' {x}) = k) (hk0 : k ≠ 0) {V E : Type*} [Fintype V] [Fintype E]
    {piece : V → Set X} {gate : E → Set X} {src tgt : E → V}
    (hopen : ∀ v, IsOpen (piece v)) (hgopen : ∀ e, IsOpen (gate e))
    (hpiece : ∀ v, ContractibleSpace ↥(piece v)) (hgate : ∀ e, ContractibleSpace ↥(gate e))
    (hcov : ∀ x, ∃ v, x ∈ piece v) (hloop : ∀ e, src e ≠ tgt e)
    (hsub : ∀ e, gate e ⊆ piece (src e) ∩ piece (tgt e))
    (hdisj : Pairwise fun e e' => Disjoint (gate e) (gate e'))
    (hmeet : ∀ i j x, i ≠ j → x ∈ piece i → x ∈ piece j →
      ∃ e, x ∈ gate e ∧ (src e = i ∧ tgt e = j ∨ src e = j ∧ tgt e = i)) :
    ∃ M, IsHomologyFinite Y M ∧
      eulerCharacteristic Y = k * ((Fintype.card V : ℤ) - Fintype.card E) := by
  have key : ∀ A : Set X, ContractibleSpace ↥A →
      IsHomologyFinite ↥(p ⁻¹' A) 1 ∧ eulerCharacteristic ↥(p ⁻¹' A) = k := fun A hA => by
    refine isHomologyFinite_covering_of_contractible (hp.restrictPreimage A) (fun x => ?_) hk0
    rw [← hk x.1]
    exact Nat.card_congr
      { toFun := fun e => ⟨e.1.1, congrArg Subtype.val e.2⟩
        invFun := fun e => ⟨⟨e.1, show p e.1 ∈ A from mem_of_eq_of_mem e.2 x.2⟩,
          Subtype.ext e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact exists_eulerCharacteristic_eq (fun v => (hopen v).preimage hp.continuous)
    (fun e => (hgopen e).preimage hp.continuous) (fun v => key _ (hpiece v))
    (fun e => key _ (hgate e)) (fun e => hcov (p e)) hloop (fun e => preimage_mono (hsub e))
    (fun e e' h => (hdisj h).preimage p) fun i j x => hmeet i j (p x)

/-- A covering of a strong deformation retract is homotopy equivalent to its pullback. -/
theorem nonempty_homotopyEquiv_pullback {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] {q : Z → A} (hq : IsCoveringMap q) (r : C(B, A)) (j : C(A, B))
    (H : C(I × B, B)) (hr : ∀ a, r (j a) = a) (h0 : ∀ b, H (0, b) = b)
    (h1 : ∀ b, H (1, b) = j (r b)) (hfix : ∀ t a, H (t, j a) = j a) :
    Nonempty (ContinuousMap.HomotopyEquiv {z : B × Z // r z.1 = q z.2} Z) := by
  have hqc := hq.continuous
  let K : C(I × {z : B × Z // r z.1 = q z.2}, A) :=
    ⟨fun a => r (H (a.1, a.2.1.1)), by fun_prop⟩
  let f : C({z : B × Z // r z.1 = q z.2}, Z) := ⟨fun y => y.1.2, by fun_prop⟩
  have hK0 : ∀ y, K (0, y) = q (f y) := fun y => (congrArg r (h0 _)).trans y.2
  let L := hq.liftHomotopy K f hK0
  have hL : ∀ a, q (L a) = K a := congrFun (hq.liftHomotopy_lifts K f hK0)
  have hL0 : ∀ y, L (0, y) = f y := hq.liftHomotopy_zero K f hK0
  -- on the retract the lifts stay
  have hstay : ∀ (a : A) (e : Z) (h : r (j a) = q e) t, L (t, ⟨(j a, e), h⟩) = e := fun a e h t =>
    congrFun (hq.eq_of_comp_eq (g₁ := fun s : I => L (s, ⟨(j a, e), h⟩)) (g₂ := fun _ => e)
      (by fun_prop) continuous_const
      (funext fun s => (hL _).trans ((congrArg r (hfix s a)).trans h)) 0 (hL0 _)) t
  -- every lift ends where it starts
  have hend : ∀ y, L (1, y) = f y := fun y => by
    let ys : I → {z : B × Z // r z.1 = q z.2} := fun s =>
      ⟨(H (s, y.1.1), L (s, y)), (hL (s, y)).symm⟩
    have hys : Continuous ys := by fun_prop
    have heq : (fun s => L (1, ys s)) = fun s => L (s, y) :=
      hq.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun s => by
        show q (L (1, ys s)) = q (L (s, y))
        rw [hL, hL]
        show r (H (1, H (s, y.1.1))) = r (H (s, y.1.1))
        rw [h1, hr]) 1 (by
        have : ys 1 = ⟨(j (r y.1.1), L (1, y)), by rw [hr, hL]; show _ = r (H (1, _)); rw [h1, hr]⟩ :=
          Subtype.ext (Prod.ext (h1 _) rfl)
        rw [this]
        exact hstay _ _ _ _)
    have h00 : ys 0 = y := Subtype.ext (Prod.ext (h0 _) (hL0 _))
    have := congrFun heq 0
    rwa [h00, hL0] at this
  let g : C(Z, {z : B × Z // r z.1 = q z.2}) := ⟨fun e => ⟨(j (q e), e), hr _⟩, by fun_prop⟩
  let G : C(I × {z : B × Z // r z.1 = q z.2}, {z : B × Z // r z.1 = q z.2}) :=
    ⟨fun a => ⟨(H (a.1, a.2.1.1), L a), (hL a).symm⟩, by fun_prop⟩
  refine ⟨{ toFun := f
            invFun := g
            left_inv := ContinuousMap.Homotopic.symm ⟨⟨G, fun y => ?_, fun y => ?_⟩⟩
            right_inv := ContinuousMap.Homotopic.refl _ }⟩
  · exact Subtype.ext (Prod.ext (h0 _) (hL0 _))
  · exact Subtype.ext (Prod.ext ((h1 _).trans (congrArg j y.2)) (hend y))

end SkeinStructure.GraphEuler

end

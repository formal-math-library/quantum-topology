import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Stars
import Canon.Other.Proofs.Lemmas.Topology.TileCocycle

/-!
# Poincaré's theorem for the figure-eight tetrahedra

Any two tiles at a point are joined by tiles there that are neighbours through faces. As hyperbolic
space is simply connected, it follows that the figure-eight group is presented by the four face
pairings, one of them trivial, and the products round the two cycles of edges.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.tile_induction`: functions on the tiles at a point that agree
  on neighbours through faces are constant.
* `Canon.UpperHalfSpace3.FigureEight.exists_hom_groupPairing`: the presentation.
-/

noncomputable section

open Matrix Set Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The neighbour of a translate of the first tetrahedron across a face. -/
def neighbour (γ : figureEightGroup) (f : Fin 4) : Tile := (γ * (groupPairing f)⁻¹, 1)

/-- A step of a cycle crosses a face. -/
theorem cycle_step (δ : figureEightGroup) (c : Fin 2) (n : Fin 6) :
    (cycleTile n = 0 ∧ (δ * cycleElt groupPairing c (n + 1), cycleTile (n + 1)) =
        neighbour (δ * cycleElt groupPairing c n) (crossing c n)) ∨
      cycleTile (n + 1) = 0 ∧ (δ * cycleElt groupPairing c n, cycleTile n) =
        neighbour (δ * cycleElt groupPairing c (n + 1)) (crossing c n) := by
  have htile : ∀ m, cycleTile m = 0 ∧ cycleTile (m + 1) = 1 ∨
      cycleTile (m + 1) = 0 ∧ cycleTile m = 1 := by decide
  rcases htile n with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl ⟨h0, Prod.ext ?_ h1⟩
    rw [neighbour, mul_assoc,
      cycleElt_step (cycleRelator_groupPairing c) h0 (Or.inl ⟨rfl, rfl⟩)]
  · refine Or.inr ⟨h0, Prod.ext ?_ h1⟩
    rw [neighbour, mul_assoc,
      cycleElt_step (cycleRelator_groupPairing c) h0 (Or.inr ⟨rfl, rfl⟩)]

/-- A function that agrees on neighbours through faces is constant on the tiles at a point. -/
theorem tile_induction {α : Type*} {x : UpperHalfSpace3} {F : Tile → α}
    (hF : ∀ γ f, x ∈ tile (γ, 0) → x ∈ tile (neighbour γ f) → F (γ, 0) = F (neighbour γ f))
    {t t' : Tile} (ht : x ∈ tile t) (ht' : x ∈ tile t') : F t = F t' := by
  obtain ⟨δ, c, hδ⟩ := exists_cycle_at x
  obtain ⟨n, hn, hγ⟩ := hδ t ht
  obtain ⟨n', hn', hγ'⟩ := hδ t' ht'
  obtain ⟨γ, i⟩ := t
  obtain ⟨γ', i'⟩ := t'
  subst hn hn' hγ hγ'
  set T : Fin 6 → Tile := fun m => (δ * cycleElt groupPairing c m, cycleTile m)
  change x ∈ tile (T n) at ht
  change x ∈ tile (T n') at ht'
  change F (T n) = F (T n')
  have hstep : ∀ m, x ∈ tile (T m) → x ∈ tile (T (m + 1)) → F (T m) = F (T (m + 1)) := by
    intro m hm hm'
    rcases cycle_step δ c m with ⟨h0, h⟩ | ⟨h0, h⟩
    · have e : T m = (δ * cycleElt groupPairing c m, 0) := Prod.ext rfl h0
      rw [e] at hm ⊢
      rw [show T (m + 1) = _ from h] at hm' ⊢
      exact hF _ _ hm hm'
    · have e : T (m + 1) = (δ * cycleElt groupPairing c (m + 1), 0) := Prod.ext rfl h0
      rw [e] at hm' ⊢
      rw [show T m = _ from h] at hm ⊢
      exact (hF _ _ hm' hm).symm
  by_cases h1 : n' = n
  · rw [h1]
  by_cases h2 : n' = n + 1
  · subst h2; exact hstep n ht ht'
  by_cases h3 : n = n' + 1
  · subst h3; exact (hstep n' ht' ht).symm
  suffices hall : ∀ m, x ∈ tile (T m) by
    have h0 : ∀ m, F (T m) = F (T 0) := by
      have e0 : F (T 0) = F (T 1) := hstep 0 (hall _) (hall _)
      have e1 : F (T 1) = F (T 2) := hstep 1 (hall _) (hall _)
      have e2 : F (T 2) = F (T 3) := hstep 2 (hall _) (hall _)
      have e3 : F (T 3) = F (T 4) := hstep 3 (hall _) (hall _)
      have e4 : F (T 4) = F (T 5) := hstep 4 (hall _) (hall _)
      intro m
      fin_cases m
      exacts [rfl, e0.symm, (e0.trans e1).symm, (e0.trans (e1.trans e2)).symm,
        (e0.trans (e1.trans (e2.trans e3))).symm,
        (e0.trans (e1.trans (e2.trans (e3.trans e4)))).symm]
    exact (h0 n).trans (h0 n').symm
  obtain ⟨u, hu, hx⟩ := ht
  obtain ⟨u', hu', hx'⟩ := ht'
  simp only [T] at hx hx'
  set g : ∀ _ : Fin 6, riley := fun m => cycleElt rileyPairing c m
  have hmove : ∀ m, toSL ((g m)⁻¹ * g n).1 • develop (cycleTile n) u =
      (δ * cycleElt groupPairing c m)⁻¹ • x := fun m => by
    rw [← toGroup_smul, map_mul, map_inv, toGroup_cycleElt, toGroup_cycleElt, ← hx, smul_smul]
    congr 1
    group
  have hzero : ∀ a, a ≠ (cycleEdge c n).1 → a ≠ (cycleEdge c n).2 → u a = 0 := by
    intro a ha1 ha2
    by_contra hua
    obtain ⟨b, -, ε, -, hb⟩ := weights_of_smul_develop_eq hu hu'
      ((hmove n').trans (by rw [← hx', inv_smul_smul])) a hua
    refine colDet_cycle_ne_zero c n n' h1 h2 h3 a ha1 ha2 b ?_
    rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_cycleElt, coe_cycleElt] at hb
    rw [hb, colDet_smul_self]
  intro m
  obtain ⟨⟨e, he, hee⟩, e', he', hee'⟩ := cycleElt_spec c n
  obtain ⟨⟨d, hd, hdd⟩, d', hd', hdd'⟩ := cycleElt_spec c m
  have himage : ∀ {v : Fin 2 → EisensteinInt} {p q : Fin 4} {a b : EisensteinInt}, a ∈ units →
      ((cycleElt pairingMatrix c n)⁻¹).1 *ᵥ v = a • vertex (cycleTile n) p →
      ((cycleElt pairingMatrix c m)⁻¹).1 *ᵥ v = b • vertex (cycleTile m) q →
      ((g m)⁻¹ * g n).1.1 *ᵥ vertex (cycleTile n) p =
          (conjugate a * b) • vertex (cycleTile m) q := by
    intro v p q a b ha h h'
    have hv : (cycleElt pairingMatrix c n).1 *ᵥ vertex (cycleTile n) p = conjugate a • v := by
      have h4 := congrArg (fun w => conjugate a • ((cycleElt pairingMatrix c n).1 *ᵥ w)) h
      rw [Matrix.mulVec_smul, smul_smul, conjugate_mul_units a ha, one_smul, Matrix.mulVec_mulVec,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mulVec] at h4
      exact h4.symm
    rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_cycleElt, coe_cycleElt,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, h',
      smul_smul]
  have he1 := himage he hee hdd
  have he2 := himage he' hee' hdd'
  set P := (cycleEdge c n).1
  set Q := (cycleEdge c n).2
  set w : Fin 4 → ℝ := Pi.single (cycleEdge c m).1 (u P) + Pi.single (cycleEdge c m).2 (u Q)
    with hw
  have hform : tileForm (cycleTile m) w = √(pairSum u) •
      ((δ * cycleElt groupPairing c m)⁻¹ • x).toHermitian := by
    rw [← hmove, toHermitian_smul, toHermitian_develop _ hu, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hu.pos.1).ne', one_smul, smul_tileForm,
      ← Finset.sum_subset (Finset.subset_univ {P, Q}) (fun a _ ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        rw [hzero a ha.1 ha.2, zero_smul]),
      Finset.sum_pair (cycleEdge_ne c n), he1, he2,
      nullForm_units_smul (mul_mem_units _ (conjugate_mem_units _ he) _ hd),
      nullForm_units_smul (mul_mem_units _ (conjugate_mem_units _ he') _ hd'), tileForm, hw]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (cycleEdge c m).1 (fun l _ hl => by simp [hl]) (by simp),
        Pi.single_eq_same]
    · rw [Finset.sum_eq_single (cycleEdge c m).2 (fun l _ hl => by simp [hl]) (by simp),
        Pi.single_eq_same]
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    have := hu.nonneg P
    have := hu.nonneg Q
    simp only [hw, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  have hsum : 0 < ∑ k, w k := by
    have h4 : u P + u Q = 1 := by
      rw [← Finset.sum_pair (cycleEdge_ne c n), Finset.sum_subset (Finset.subset_univ _)
        (fun a _ ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          exact hzero a ha.1 ha.2), hu.sum_eq_one]
    simp [hw, Finset.sum_add_distrib, h4]
  obtain ⟨hw', hdev⟩ := exists_develop_eq _ _ hw0 hform hsum (Real.sqrt_pos.2 hu.pos.1)
  exact ⟨_, hw', by simp only [T, hdev, smul_inv_smul]⟩

/-- A face point of the first tetrahedron, moved by its pairing, lies in the second. -/
theorem exists_mem_neighbour (γ : figureEightGroup) (f : Fin 4) :
    ∃ x, x ∈ tile (γ, 0) ∧ x ∈ tile (neighbour γ f) := by
  set u : Fin 4 → ℝ := fun a => if a = f then 0 else 1 / 3 with hudef
  have hu : IsWeight u := by
    refine ⟨fun a => by simp only [hudef]; split_ifs <;> norm_num, ?_, fun a => by
      simp only [hudef]; split_ifs <;> norm_num⟩
    fin_cases f <;> simp [hudef, Fin.sum_univ_four] <;> norm_num
  obtain ⟨hw, hdev⟩ := smul_develop_of_support (pairingEquiv f) hu fun a ha =>
    (pairing_spec f).2.2 a fun h => ha (by simp [hudef, h])
  refine ⟨γ • develop 0 u, ⟨u, hu, rfl⟩, _, hw, ?_⟩
  simp only [neighbour, mul_smul]
  rw [← hdev, groupPairing, show toSL (pairingMatrix f) • develop 0 u =
    toGroup (rileyPairing f) • develop 0 u from rfl, inv_smul_smul]

variable {H : Type*} [Group H] {P : Fin 4 → H}

/-- Values for the tiles at a point, compatible with the pairings, for images of the pairings
with trivial products round the cycles. -/
theorem exists_starValue (hP : ∀ c, cycleRelator P c = 1) (x : UpperHalfSpace3) :
    ∃ q : Tile → H, ∀ γ f, x ∈ tile (γ, 0) → x ∈ tile (neighbour γ f) →
      q (neighbour γ f) = q (γ, 0) * (P f)⁻¹ := by
  classical
  obtain ⟨δ, c, hδ⟩ := exists_cycle_at x
  refine ⟨fun t => if h : ∃ n, cycleTile n = t.2 ∧ t.1 = δ * cycleElt groupPairing c n then
    cycleElt P c h.choose else 1, fun γ f h0 h1 => ?_⟩
  simp only
  rw [dif_pos (hδ _ h0), dif_pos (hδ _ h1)]
  obtain ⟨he0, he⟩ := (hδ _ h0).choose_spec
  obtain ⟨ho0, ho⟩ := (hδ _ h1).choose_spec
  generalize (hδ _ h0).choose = e at he0 he ⊢
  generalize (hδ _ h1).choose = o at ho0 ho ⊢
  simp only [neighbour] at he0 he ho0 ho
  refine cycleElt_step (hP c) he0 (exists_step_of_cycleElt c e o f he0 ho0 ?_)
  rw [← coe_cycleElt, ← coe_cycleElt,
    show (cycleElt rileyPairing c e).1 * (pairingMatrix f)⁻¹ =
      (cycleElt rileyPairing c e * (rileyPairing f)⁻¹ : riley).1 from rfl]
  refine eq_or_eq_neg_of_toGroup_eq ?_
  rw [map_mul, map_inv, toGroup_cycleElt, toGroup_cycleElt]
  rw [he, mul_assoc] at ho
  exact mul_left_cancel ho

/-- **Poincaré's theorem** for the figure-eight group: it is presented by the pairings of the
faces, the third of them trivial, and the products round the two cycles of edges. -/
theorem exists_hom_groupPairing (h2 : P 2 = 1) (hP : ∀ c, cycleRelator P c = 1) :
    ∃ ρ : figureEightGroup →* H, ∀ f, ρ (groupPairing f) = P f := by
  choose q hq using exists_starValue hP
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  have hopen := isOpen_tileStar
  obtain ⟨Φ, hΦ⟩ := exists_tileValue (A := tile) (q := q) exists_mem_tile hopen
    isPreconnected_tile fun x y hy t t' ht ht' =>
      tile_induction (F := fun t => q x t * (q y t)⁻¹) (fun γ f h0 h1 => by
        simp [hq x γ f (hy _ h0) (hy _ h1), hq y γ f h0 h1, mul_assoc]) ht ht'
  have hrel : ∀ γ f, Φ (neighbour γ f) = Φ (γ, 0) * (P f)⁻¹ := by
    intro γ f
    obtain ⟨x, h0, h1⟩ := exists_mem_neighbour γ f
    have h := hΦ x _ _ h0 h1
    rw [hq x γ f h0 h1, mul_inv_eq_iff_eq_mul] at h
    simp [h, mul_assoc]
  have htwo : ∀ γ, Φ (γ, 1) = Φ (γ, 0) := fun γ => by
    have hR : groupPairing 2 = 1 := by
      rw [groupPairing, show rileyPairing 2 = 1 from Subtype.ext rfl, map_one]
    simpa [neighbour, hR, h2] using hrel γ 2
  set φ : figureEightGroup → H := fun γ => (Φ (1, 0))⁻¹ * Φ (γ, 0) with hφ
  have hneigh : ∀ γ f, φ (γ * (groupPairing f)⁻¹) = φ γ * (P f)⁻¹ := fun γ f => by
    simp [hφ, ← htwo (γ * (groupPairing f)⁻¹), ← hrel, neighbour, mul_assoc]
  have hmul : ∀ γ γ', φ (γ * γ') = φ γ * φ γ' := by
    intro γ γ'
    set Ψ : Tile → H := fun t => φ (γ * t.1)
    set Ψ' : Tile → H := fun t => φ t.1
    have hloc : ∀ A : Tile → H, (∀ δ f, A (neighbour δ f) = A (δ, 0) * (P f)⁻¹) →
        ∀ x t t', x ∈ tile t → x ∈ tile t' → A t * (q x t)⁻¹ = A t' * (q x t')⁻¹ :=
      fun A hA x t t' ht ht' => tile_induction (F := fun t => A t * (q x t)⁻¹)
        (fun δ f h0 h1 => by simp [hA δ f, hq x δ f h0 h1, mul_assoc]) ht ht'
    have hone : φ 1 = 1 := by simp [hφ]
    have h := tileValue_unique exists_mem_tile hopen (Φ := Ψ') (Ψ := Ψ)
      (hloc _ fun δ f => hneigh δ f) (hloc _ fun δ f => by
        simp only [Ψ, neighbour, ← mul_assoc]
        exact hneigh _ f)
      (t := ((1 : figureEightGroup), (0 : Fin 2))) (t' := (γ', 0))
      (isNonempty_tile _) (isNonempty_tile _)
    simp only [Ψ, Ψ', mul_one, hone, inv_one] at h
    rw [h, inv_mul_cancel_right]
  refine ⟨⟨⟨φ, by simp [hφ]⟩, hmul⟩, fun f => ?_⟩
  have h := hneigh (groupPairing f) f
  rw [mul_inv_cancel, show φ 1 = 1 by simp [hφ], eq_comm, mul_inv_eq_one] at h
  exact h

end Canon.UpperHalfSpace3.FigureEight

end

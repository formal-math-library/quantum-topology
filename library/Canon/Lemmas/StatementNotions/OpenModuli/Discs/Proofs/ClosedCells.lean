/-
Discs of closed paths are cells.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.CellCriterion
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.LeastSeams
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.ClosedDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.FewCells
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Injective
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.TriangleTerm
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamChains
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.ClosedBoundary

/-!
# The cells of closed paths

The value of the disc of a closed path is a cell of filling systems of a disc. All of its simplices
begin with the least filling system. Its boundary is the sum of the terms of the A∞ relation, whose
simplices begin with the least filling system and one seam, a different one for each term. The term
that cuts off a triangle is a cell by induction, and this determines the whole chain.

## Main results

* `StatementNotions.OpenModuli.exists_isCell_of_boundary`: cells of discs from their boundaries.
* `StatementNotions.OpenModuli.exists_isCell_closedDisc`: the discs of closed paths are cells.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily OrientedCategory Universal ChainDGCategory

namespace FlaggedFamily

variable {L : Type u} {T : OrientationTheory L} {α β : OpenBoundary L} {P : Type} [PartialOrder P]
  (x : FlaggedFamily T α.1 β.1 0 P) (K : Type u) [CommRing K] (d : ℤ)

/-- Boundaries of chains of filling systems. -/
theorem boundary_chains (c : (ofSSet (nerve (ULift.{u} P))).Chains K 0) :
    boundary K d _ (x.chains K d c) = x.chains K d (boundary K 0 _ c) := by
  refine LinearMap.congr_fun (f := boundary K d _ ∘ₗ x.chains K d)
    (g := x.chains K d ∘ₗ boundary K 0 _) (chains_ext fun {n} σ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chains_chain, boundary_chain, boundary_chain]
  cases n with
  | zero => exact (map_zero _).symm
  | succ n =>
    rw [faceSum, faceSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, chains_chain]
    exact congrArg _ (congrArg _ (x.map_simplex (SimplexCategory.δ j) σ))

/-- Chains of filling systems have the degree of the surface. -/
theorem chains_mem {m : ℤ} {c : (ofSSet (nerve (ULift.{u} P))).Chains K 0}
    (hc : c ∈ (ofSSet (nerve (ULift.{u} P))).ofDegree K 0 m) :
    x.chains K d c ∈ ((fillingFlags T).hom α β).ofDegree K d (m + d * T.degree x.surface) := by
  refine mem_of_mem_ofDegree _ _ (fun n σ e => ?_) hc
  rw [chains_chain, ← e, zero_mul, add_zero,
    ← (degree_flagClass (x.pull id (nerveHom σ))).trans (T.degree_comap _ _)]
  exact chain_mem _

end FlaggedFamily

/-- A chain is homogeneous if its image under an injective graded map is. -/
theorem exists_mem_ofDegree {P : Type u} [PartialOrder P] {K : Type u} [CommRing K] {d : ℤ}
    {Y : OrientedSimplicialSet.{u}} {F : (ofSSet (nerve P)).Chains K 0 →ₗ[K] Y.Chains K d}
    (hF : Function.Injective F) {e : ℤ}
    (he : ∀ {m c}, c ∈ (ofSSet (nerve P)).ofDegree K 0 m → F c ∈ Y.ofDegree K d (m + e)) {k : ℤ}
    {c : (ofSSet (nerve P)).Chains K 0} (hc : F c ∈ Y.ofDegree K d k) :
    ∃ m : ℕ, c ∈ (ofSSet (nerve P)).ofDegree K 0 m := by
  have key (m : ℤ) : F (DirectSum.decompose ((ofSSet (nerve P)).ofDegree K 0) c m) =
      DirectSum.decompose (Y.ofDegree K d) (F c) (m + e) := by
    clear hc
    induction c using DirectSum.Decomposition.inductionOn ((ofSSet (nerve P)).ofDegree K 0) with
    | zero => simp
    | @homogeneous i c =>
      obtain rfl | h := eq_or_ne i m
      · rw [DirectSum.decompose_of_mem_same _ c.2, DirectSum.decompose_of_mem_same _ (he c.2)]
      · rw [DirectSum.decompose_of_mem_ne _ c.2 h, DirectSum.decompose_of_mem_ne _ (he c.2)
          (fun h' => h (add_right_cancel h')), map_zero]
    | add c c' h h' => simp [h, h']
  have h1 (m : ℤ) (hm : m ≠ k - e) :
      (DirectSum.decompose ((ofSSet (nerve P)).ofDegree K 0) c m : (ofSSet (nerve P)).Chains K 0) =
        0 := hF (by
    rw [key, DirectSum.decompose_of_mem_ne _ hc (fun h => hm (by omega)), map_zero])
  classical
  have h2 : c ∈ (ofSSet (nerve P)).ofDegree K 0 (k - e) := by
    rw [← DirectSum.sum_support_decompose ((ofSSet (nerve P)).ofDegree K 0) c]
    refine sum_mem fun m _ => ?_
    obtain rfl | hm := eq_or_ne m (k - e)
    · exact SetLike.coe_mem _
    · exact (h1 m hm).symm ▸ zero_mem _
  obtain h | h := le_or_gt 0 (k - e)
  · exact ⟨(k - e).toNat, (Int.toNat_of_nonneg h).symm ▸ h2⟩
  · refine ⟨0, (Submodule.span_le.2 ?_) h2⟩
    rintro _ ⟨n, σ, hn, -⟩
    omega

/-- A chain whose simplices begin with `b` is a cell over `b` if its boundary consists of a cell
over a minimal greater element `a` and of chains that begin with other elements. -/
theorem IsCell.of_terms {P : Type u} [PartialOrder P] {K : Type u} [Field K] {dim : P → ℕ} {d : ℤ}
    (h : HasSphericalLinks K dim) {Y : OrientedSimplicialSet.{u}}
    {F : (ofSSet (nerve P)).Chains K 0 →ₗ[K] Y.Chains K d} (hF : Function.Injective F)
    (hd : ∀ c, boundary K d Y (F c) = F (boundary K 0 _ c)) {b a : P} (hba : b ≠ a)
    (ha : ∀ x, b < x → ¬ x < a) {m : ℕ} {x : (ofSSet (nerve P)).Chains K 0}
    (hx : x ∈ (ofSSet (nerve P)).ofDegree K 0 m) (hb : startPart K b x = x) {ι : Type*}
    [DecidableEq ι] {s : Finset ι} {k : ι → K} {t : ι → Y.Chains K d}
    (ht : boundary K d Y (F x) = ∑ i ∈ s, k i • t i)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hk : k i₀ ≠ 0) (hs : ∀ i ∈ s, i ≠ i₀ → ∃ A c, startPart K A c = c ∧
      F c = t i ∧ A ≠ b ∧ A ≠ a) {y : (ofSSet (nerve P)).Chains K 0} (hy : F y = t i₀)
    (hc : IsCell dim a y) : IsCell dim b x := by
  have hya := (isCell_iff.1 hc).2.1
  have key : boundary K 0 _ x - k i₀ • y ∈ LinearMap.ker (startPart K b) ⊓
      LinearMap.ker (startPart K a) := by
    suffices H : F (boundary K 0 _ x - k i₀ • y) ∈ (LinearMap.ker (startPart K b) ⊓
        LinearMap.ker (startPart K a)).map F by
      obtain ⟨w, hw, h⟩ := H
      exact hF h ▸ hw
    rw [map_sub, map_smul, ← hd, ht, hy, ← Finset.add_sum_erase s _ hi₀, add_sub_cancel_left]
    refine sum_mem fun i hi => Submodule.smul_mem _ _ ?_
    obtain ⟨hi, hi'⟩ := Finset.mem_erase.1 hi
    obtain ⟨A, c, hA, hc, hAb, hAa⟩ := hs i hi' hi
    refine ⟨c, ⟨?_, ?_⟩, hc⟩
    · rw [← hA]
      exact startPart_startPart_of_ne hAb.symm c
    · rw [← hA]
      exact startPart_startPart_of_ne hAa.symm c
  obtain ⟨h1, h2⟩ := key
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h1 h2
  refine .of_boundary h ha hx hb ?_ ?_
  · rw [h1, ← hya, startPart_startPart_of_ne hba, smul_zero]
  · rw [h2, hya]
    exact hc.smul hk

section Discs

variable {L K : Type u} [Field K] {d : ℤ}

/-- **Cells of filling systems of discs** from their boundaries. -/
theorem exists_isCell_of_boundary [CharZero K] {α β : OpenBoundary L} {S : SurfaceFamily α.1 β.1 0}
    (hS : S.IsThick) [SimplyConnectedSpace S.carrier]
    [Nonempty (Fin α.1.numOpen ⊕ Fin β.1.numOpen)] (o : (orientationTheory L).Or S)
    {f : ((fillingFlags (orientationTheory L)).hom α β).Chains K d} {r : ℤ}
    (hf : f ∈ ((fillingFlags (orientationTheory L)).hom α β).ofDegree K d r) {A : S.Fillings}
    (hA : f ∈ startChains K d ((S.allFillings o).simplex (ComposableArrows.mk₀ ⟨A⟩)))
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ι → K}
    {t : ι → ((fillingFlags (orientationTheory L)).hom α β).Chains K d}
    (ht : boundary K d _ f = ∑ i ∈ s, k i • t i) {i₀ : ι} (hi₀ : i₀ ∈ s) (hk : k i₀ ≠ 0)
    {B : ι → S.Fillings} (hB : ∀ i ∈ s,
      t i ∈ startChains K d ((S.allFillings o).simplex (ComposableArrows.mk₀ ⟨B i⟩)))
    (hBA : ∀ i ∈ s, B i ≠ A ∧ (i ≠ i₀ → B i ≠ B i₀)) (hAB : ∀ x, A < x → ¬ x < B i₀)
    {C : S.Fillings} {y} (hy : t i₀ = (S.allFillings o).chains (α := α) (β := β) K d y)
    (hy' : ∀ dim, HasSphericalLinks K dim → IsCell dim ⟨C⟩ y) :
    ∃ c, f = (S.allFillings o).chains (α := α) (β := β) K d c ∧
      ∀ dim, HasSphericalLinks K dim → IsCell dim ⟨A⟩ c := by
  have hF : Function.Injective ((S.allFillings o).chains (α := α) (β := β) K d) :=
    (isDiscs_next_of_nonempty S).injective_chains hS K (.inr Multiset.nodup_zero) o
  obtain ⟨c, hc, rfl⟩ := exists_chains_eq_of_mem_startChains hS o A hA
  obtain ⟨m, hm⟩ := exists_mem_ofDegree hF (fun h => (S.allFillings o).chains_mem K d h) hf
  refine ⟨c, rfl, fun dim hdim => ?_⟩
  obtain ⟨c₀, h0, h0'⟩ := exists_chains_eq_of_mem_startChains hS o _ (hB i₀ hi₀)
  obtain rfl : c₀ = y := hF (h0'.trans hy)
  have hC := isCell_iff.1 (hy' dim hdim)
  obtain rfl : C = B i₀ := by
    by_contra hne
    refine hC.1 ?_
    rw [← h0, ← hC.2.1, startPart_startPart_of_ne fun h => hne (congrArg ULift.down h).symm]
  refine .of_terms hdim hF ((S.allFillings o).boundary_chains K d)
    (fun h => (hBA i₀ hi₀).1 (congrArg ULift.down h).symm) (fun x => hAB x.down) hm hc ht hi₀ hk
      (fun i hi hi' => ?_) h0' (hy' dim hdim)
  obtain ⟨c', h, h'⟩ := exists_chains_eq_of_mem_startChains hS o _ (hB i hi)
  exact ⟨_, c', h, h', fun h => (hBA i hi).1 (congrArg ULift.down h),
    fun h => (hBA i hi).2 hi' (congrArg ULift.down h)⟩

theorem ofNat_sideMark {k N : ℕ} (h : N = k + 1) (e : Fin N ⊕ Fin 0) (s : Bool) :
    Fin.ofNat (k + 1) (sideMark e s) = halfDiscMarks k (((Equiv.sumEmpty (Fin N) (Fin 0)).trans
      ((finCongr h).trans finSumFinEquiv.symm)) e) (e.isLeft ^^ (((Equiv.sumEmpty (Fin N)
        (Fin 0)).trans ((finCongr h).trans finSumFinEquiv.symm)) e).isLeft ^^ s) := by
  subst h
  rcases e with i | i
  · induction i using Fin.addCases with
    | left j =>
      have := j.2
      cases s <;> ext <;> simp [sideMark, halfDiscMarks, this.ne]
    | right j => cases s <;> ext <;> simp [sideMark, halfDiscMarks]
  · exact i.elim0

theorem sideMark_mod {k N : ℕ} (h : N = k + 1) (i : Fin N) (s : Bool) :
    sideMark (.inl i : Fin N ⊕ Fin 0) s % (k + 1) = (i.1 + s.toNat) % (k + 1) := by
  subst h
  cases s
  · rfl
  · by_cases h : i.1 = k <;> simp [sideMark, h]

theorem sideMark_next {N : ℕ} {k l : Fin N} (h : l.1 = (k.1 + 1) % N) :
    sideMark (.inl l : Fin N ⊕ Fin 0) false = sideMark (.inl k : Fin N ⊕ Fin 0) true := by
  have := k.2
  by_cases hk : k.1 + 1 = N
  · simp [sideMark, h, hk]
  · simp [sideMark, h, hk, Nat.mod_eq_of_lt (show k.1 + 1 < N by omega)]

/-- **Thick discs** with the open boundaries of a closed path. -/
theorem exists_isThick_isPolygon (P : List L) (hP : P ≠ []) :
    ∃ S : SurfaceFamily (openBoundary (ChainFactorization.arcs P ++ [(P.getLast hP, P.head hP)]))
      (openBoundary []) 0, S.IsThick ∧ S.IsPolygon sideMark := by
  have hT := isSmooth_orientationTheory L
  obtain ⟨k, hk⟩ : ∃ k, P.length = k + 1 := ⟨P.length - 1, by
    have := List.length_pos_iff.2 hP
    omega⟩
  have hl : (ChainFactorization.arcs P ++ [(P.getLast hP, P.head hP)]).length = k + 1 := by
    simp [ChainFactorization.arcs, hk]
  obtain ⟨X, hX⟩ := exists_isPolygon (n := 0) (k := k)
    (α := openBoundary (ChainFactorization.arcs P ++ [(P.getLast hP, P.head hP)]))
    (β := openBoundary []) rfl rfl
    ((Equiv.sumEmpty _ (Fin 0)).trans ((finCongr hl).trans finSumFinEquiv.symm))
    (fun i => P[i.1]'(i.2.trans_eq hk.symm)) (v := fun e s => Fin.ofNat (k + 1) (sideMark e s))
    (ofNat_sideMark hl) fun e s => by
      rcases e with i | i
      · have hi : i.1 < P.length := i.2.trans_eq (hl.trans hk.symm)
        have h := TheoryCalabiYau.getElem_closedPath P hP i i.2 hi
        have hs := sideMark_mod hl i
        cases s
        · exact (congrArg Prod.fst h).trans (getElem_congr rfl (((Nat.mod_eq_of_lt
            (hi.trans_eq hk)).symm).trans (hs false).symm) _)
        · exact (congrArg Prod.snd h).trans (getElem_congr rfl ((congrArg ((i.1 + 1) % ·) hk).trans
            (hs true).symm) _)
      · exact i.elim0
  have := hX.simplyConnectedSpace
  obtain ⟨o, ho⟩ := exists_isStandard (X := X) zero_le_one
  let x : FlaggedFamily (orientationTheory L) _ _ 0 (Fin (0 + 1)) :=
    ⟨X, o, fun _ => X.leastArcs, fun _ => isFilling_leastArcs, fun _ _ _ => subset_rfl⟩
  obtain ⟨x', hx', h⟩ := exists_joined_isThick (α := seqBoundary _) (β := seqBoundary _) hT x
  exact ⟨x'.surface, hx', ((FlaggedFamily.iff_of_joined (Q := fun x' => x'.IsDisc sideMark)
    (fun h hx => hx.of_isIso h) (fun x θ => FlaggedFamily.isDisc_pull _ _ _) h).1
      ⟨⟨this, fun h => hX.side_eq (congrArg _ h)⟩, ho⟩).isPolygon⟩

/-- **Discs of closed paths are cells** over the least filling system. -/
theorem exists_isCell_closedDisc [CharZero K] (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ []) :
    ∃ (X : SurfaceFamily (openBoundary (ChainFactorization.arcs P ++
          [(P.getLast hP', P.head hP')])) (openBoundary []) 0) (o : (orientationTheory L).Or X)
        (c : (ofSSet (nerve (ULift.{u} X.Fillings))).Chains K 0), X.IsThick ∧
      SimplyConnectedSpace X.carrier ∧
        (∀ k l, l.1 = (k.1 + 1) % P.length → X.next (.inl l) = .inl k) ∧
          Universal.closedDisc (contraction L K d).disc P hP hP' =
              (X.allFillings o).chains (α := seqBoundary _) (β := seqBoundary _) K d c ∧
            ∀ dim (A : X.Fillings), HasSphericalLinks K dim → A.1 = X.leastArcs →
              IsCell dim ⟨A⟩ c := by
  induction h : P.length using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  subst h
  obtain h | h := hP.eq_or_lt
  · exact exists_isCell_closedDisc_of_length_eq h.symm hP'
  obtain ⟨S, hS, hS'⟩ := exists_isThick_isPolygon P hP'
  have := hS'.simplyConnectedSpace
  obtain ⟨o, -⟩ := exists_isStandard (X := S) zero_le_one
  obtain ⟨A, hA, hD⟩ := closedDisc_mem_startChains (K := K) (d := d) P hP hP' hS hS' o
  have hN : (openBoundary (ChainFactorization.arcs P ++ [(P.getLast hP', P.head hP')])).numOpen =
      P.length := by
    simp [openBoundary, ChainFactorization.arcs]
    omega
  have hn (k l) (hl : l.1 = (k.1 + 1) % P.length) : S.next (.inl l) = .inl k :=
    hS'.next_eq (sideMark_next (hl.trans (congrArg _ hN.symm)))
  have ho := length_outer P 0 2 (by omega) h
  obtain ⟨Y, o', c', -, hY, hY', hc', hc''⟩ := ih _ (by
    have := length_outer_eq P (r := 0) (s := 2) (by omega) (by omega)
    omega) (outer P 0 2) ho (List.ne_nil_of_length_pos (by omega)) rfl
  obtain ⟨C, y, hy, hy'⟩ := exists_isCell_relationTerm P h hP' (by omega) _ hY' hc'
    (A := ⟨_, isFilling_leastArcs⟩) (fun dim hdim => hc'' dim _ hdim rfl) hS hn o
  have hB (i : ℕ × ℕ) : ∃ B : S.Fillings, ∀ (h : i.1 + i.2 < P.length) (hs : 2 ≤ i.2)
      (hs' : i.2 + 2 ≤ P.length), (∀ j k, j.1 = i.1 → k.1 = i.1 + i.2 →
        B.1 = S.seamArcs (S.side (.inl j) false) (S.side (.inl k) false)) ∧
          closing (contraction L K d).disc (p := P.head hP') (q := P.getLast hP')
            (relationTerm (contraction L K d).disc P hP i.1 i.2 h hs hs') ∈
              startChains K d ((S.allFillings o).simplex (α := seqBoundary _) (β := seqBoundary _)
                (ComposableArrows.mk₀ ⟨B⟩)) := by
    by_cases h : i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length
    · obtain ⟨B, hB⟩ := closing_relationTerm_mem_startChains (K := K) (d := d) P hP hP' hS hS' o
        h.1 h.2.1 h.2.2
      exact ⟨B, fun _ _ _ => hB⟩
    · exact ⟨A, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose B hB using hB
  obtain ⟨k, hk, hd⟩ := (contraction L K d).exists_d_closedDisc P hP hP'
  have hseam {i : ℕ × ℕ} (h : i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length) :=
    (hB i h.1 h.2.1 h.2.2).1 ⟨i.1, by omega⟩ ⟨i.1 + i.2, by omega⟩ rfl rfl
  have h02 : 0 + 2 < P.length ∧ 2 ≤ 2 ∧ 2 + 2 ≤ P.length := ⟨by omega, le_rfl, h⟩
  have hi {i} (hi : i ∈ (Finset.range P.length ×ˢ Finset.range P.length).filter
      fun i => i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length) := (Finset.mem_filter.1 hi).2
  have : Nonempty (Fin (seqBoundary (ChainFactorization.arcs P ++
      [(P.getLast hP', P.head hP')])).1.numOpen ⊕
        Fin (seqBoundary ([] : List (L × L))).1.numOpen) := ⟨.inl ⟨0, hN ▸ by omega⟩⟩
  have h1 : Universal.closedDisc (contraction L K d).disc P hP hP' ∈ homDeg _ _
      ((P.length : ℤ) - 3 + (Disc.pairing (P.head hP') (P.getLast hP')).deg d) :=
    closing_mem_homDeg ((contraction L K d).disc_mem_homDeg (.pairing (P.head hP') (P.getLast hP')))
      ((contraction L K d).mult_mem_homDeg P hP)
  have hc {i : ℕ × ℕ} (h : i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length) :
      ∃ c ∈ (B i).1, c ∉ S.leastArcs ∧ c.parts =
        (S.side (.inl ⟨i.1, by omega⟩) false, S.side (.inl ⟨i.1 + i.2, by omega⟩) false) := by
    obtain ⟨c, hc⟩ := ArcClass.exists_parts_eq (S.side (.inl ⟨i.1, by omega⟩) false)
      (S.side (.inl ⟨i.1 + i.2, by omega⟩) false)
    exact ⟨c, (hseam h).ge (.inr (.inl hc)), hS'.notMem_leastArcs rfl
      (show i.1 + 2 ≤ i.1 + i.2 by omega) (show i.1 + i.2 + 2 ≤ i.1 + _ by omega) hc, hc⟩
  have h3 {i : ℕ × ℕ} (h : i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length) :
      B i ≠ A ∧ (i ≠ (0, 2) → B i ≠ B (0, 2)) := by
    obtain ⟨c, h1, h2, h3⟩ := hc h
    refine ⟨fun h' => h2 (hA.le (h' ▸ h1)), fun hi h' => ?_⟩
    rw [h', hseam h02] at h1
    obtain h1 | h1 := h1.resolve_left h2
    · rw [h3, Prod.mk.injEq] at h1
      have h4 := congrArg Fin.val (eq_of_side_eq h1.1)
      have h5 := congrArg Fin.val (eq_of_side_eq h1.2)
      exact hi (Prod.ext h4 (by simp at h4 h5 ⊢; omega))
    · rw [h3, Prod.mk.injEq] at h1
      have h4 := congrArg Fin.val (eq_of_side_eq h1.1)
      have h5 := congrArg Fin.val (eq_of_side_eq h1.2)
      simp at h4 h5
      omega
  have h4 (x) (hx : A < x) : ¬ x < B (0, 2) := fun hx' => by
    obtain ⟨c, hc, hc'⟩ := Set.exists_of_ssubset hx
    exact hx'.2 ((hseam h02).le.trans (x.2.seamArcs_subset hc (fun h => hc' (hA.ge h))
      ((hseam h02).le (hx'.1 hc))))
  obtain ⟨c, hc, hc'⟩ := exists_isCell_of_boundary (α := seqBoundary _) (β := seqBoundary _) hS o
    (f := Universal.closedDisc (contraction L K d).disc P hP hP') h1 hD hd
    (i₀ := (0, 2)) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 (by omega)⟩, h02⟩) (hk _).ne_zero (B := B) (fun i h =>
        (congrArg (· ∈ startChains K d _) (dif_pos (hi h))).mpr
          (hB i (hi h).1 (hi h).2.1 (hi h).2.2).2)
      (fun i h => h3 (hi h)) h4 (y := y) ((dif_pos h02).trans hy) hy'
  refine ⟨S, o, c, hS, inferInstance, hn, hc, fun dim A' hdim hA' => ?_⟩
  obtain rfl : A' = A := Subtype.ext (hA'.trans hA.symm)
  exact hc' dim hdim

end Discs

end StatementNotions.OpenModuli

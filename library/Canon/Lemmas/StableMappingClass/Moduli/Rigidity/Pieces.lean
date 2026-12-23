/-
The pieces left out by a curve nearly within a stable curve.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Cut

/-!
# The pieces of a curve nearly within a stable curve

A stable curve `D` nearly within a stable curve `C` by `h` consists of the image of the core and
open pieces, one at each branch and mark of `C`, each a disc round one special point or an
annulus shared by the two ends of a node.  So `h` cuts `D`, and stability of `C` gives the three
rims that the rigidity of such cuts needs.

## Main results

* `StableMappingClass.Moduli.IsNearlyWithinBy.exists_isPieceSystem`
* `StableMappingClass.Moduli.three_le_ncard_specialPoint`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- The branches and marks of a stable curve, in the order of the coordinates of a curve nearly
within it. -/
def specialPoint (C : StableNodalCurve g n) : (Fin C.nodes × Bool) ⊕ Fin n → C.carrier :=
  Sum.elim (toNodalCurve C).branch C.mark

/-- The other end of a node; a mark is its own other end. -/
def otherEnd {ι : Type*} : (ι × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n :=
  Sum.map (Prod.map id Bool.not) id

/-- The branches and marks are different points. -/
theorem specialPoint_injective (C : StableNodalCurve g n) : Injective (specialPoint C) :=
  Injective.sumElim C.injective_branch C.injective_mark fun p i h => C.mark_ne_branch i p h.symm

/-- The branches and marks are the special points. -/
theorem range_specialPoint (C : StableNodalCurve g n) :
    range (specialPoint C) = C.branchSet ∪ range C.mark := by
  rw [specialPoint, Sum.elim_range, ← toNodalCurve_branchSet]
  rfl

/-- A component of genus zero of a stable curve has three special points. -/
theorem three_le_ncard_specialPoint (C : StableNodalCurve g n) (x : C.carrier)
    (hx : Surface.genus (connectedComponent x) = 0) :
    3 ≤ {s | s ∈ (univ : Set ((Fin C.nodes × Bool) ⊕ Fin n)) ∧
      ConnectedComponents.mk (specialPoint C s) = ConnectedComponents.mk x}.ncard := by
  have h := C.stable x (by omega)
  rw [hx] at h
  have e : {s // specialPoint C s ∈ connectedComponent x} ≃
      {p : Fin C.nodes × Bool // (toNodalCurve C).branch p ∈ connectedComponent x} ⊕
        {i // C.mark i ∈ connectedComponent x} := Equiv.subtypeSum
  rw [← Nat.card_coe_set_eq]
  have e' : {s | s ∈ (univ : Set ((Fin C.nodes × Bool) ⊕ Fin n)) ∧
      ConnectedComponents.mk (specialPoint C s) = ConnectedComponents.mk x} ≃
        {s // specialPoint C s ∈ connectedComponent x} :=
    Equiv.subtypeEquivRight fun s => by
      simp only [mem_ofPred_eq, mem_univ, true_and]
      exact ConnectedComponents.coe_eq_coe'
  rw [Nat.card_congr (e'.trans e), Nat.card_sum]
  simp only [NodalCurve.branch] at *
  omega

/-- The set `W` of `D` is a region of the plane with at most one hole, or a disc round one
special point. -/
def IsPlanarRegion (D : StableNodalCurve g n) (W : Set D.carrier) : Prop :=
  ∃ (φ : OpenPartialHomeomorph D.carrier ℂ) (R : ℝ) (H : Set ℂ), φ.source = W ∧ 0 ≤ R ∧
    IsPreconnected H ∧ φ.target ⊆ ball 0 R ∧
    ball 0 R \ φ.target ∪ φ '' (φ.source ∩ (D.branchSet ∪ range D.mark)) ⊆ H ∧
    H ∩ φ.target ⊆ φ '' (φ.source ∩ (D.branchSet ∪ range D.mark))

/-- An open set parametrised by an open subset of a compact set of the plane has a chart. -/
theorem exists_chart_of_injOn {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : ℂ → Y}
    {K V : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K) (hV : IsOpen V)
    (hVK : V ⊆ K) (hfV : IsOpen (f '' V)) :
    ∃ φ : OpenPartialHomeomorph Y ℂ, φ.source = f '' V ∧ φ.target = V ∧
      ∀ w ∈ V, φ (f w) = w :=
  ⟨{ toFun := invFunOn f K
     invFun := f
     source := f '' V
     target := V
     map_source' := by
      rintro _ ⟨w, hw, rfl⟩
      rwa [hinj.leftInvOn_invFunOn (hVK hw)]
     map_target' := fun w hw => mem_image_of_mem f hw
     left_inv' := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hinj.leftInvOn_invFunOn (hVK hw)]
     right_inv' := fun w hw => hinj.leftInvOn_invFunOn (hVK hw)
     open_source := hfV
     open_target := hV
     continuousOn_toFun := (Jordan.continuousOn_invFunOn hK hf hinj).mono (image_mono hVK)
     continuousOn_invFun := hf.mono hVK }, rfl, rfl,
    fun w hw => hinj.leftInvOn_invFunOn (hVK hw)⟩

/-- The open disc inside a marked disc whose circle is its meet with a closed set. -/
theorem IsMarkedDisc.exists_piece {A N O : Set D.carrier} {p : D.carrier}
    (hN : IsMarkedDisc D A p N) (hO : IsClosed O) (hcov : O ∪ N = univ) (hON : O ∩ N = A) :
    IsOpen (N \ O) ∧ IsPreconnected (N \ O) ∧
      (N \ O) ∩ (D.branchSet ∪ range D.mark) = {p} ∧ IsPlanarRegion D (N \ O) := by
  classical
  obtain ⟨a, ha, rfl, rfl, rfl, hp⟩ := hN
  set f : ℂ → D.carrier := fun w =>
    if hw : w ∈ closedBall (0 : ℂ) 1 then a ⟨w, hw⟩ else a ⟨0, mem_closedBall_self zero_le_one⟩
  have hfw : ∀ w : closedBall (0 : ℂ) 1, f w = a w := fun w => dif_pos w.2
  have hcont : ContinuousOn f (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (a.continuous.congr fun w => (hfw w).symm)
  have hinj : InjOn f (closedBall 0 1) := fun v hv w hw he => by
    simp only [f, dif_pos hv, dif_pos hw] at he
    exact congrArg Subtype.val (ha he)
  have himg : range a \ O = f '' ball 0 1 := by
    ext y
    constructor
    · rintro ⟨⟨w, rfl⟩, hwO⟩
      refine ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h => ?_), hfw w⟩
      exact hwO ((hON.symm.subset ⟨w, h, rfl⟩ : a w ∈ O ∩ range a)).1
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨⟨w, ball_subset_closedBall hw⟩, (hfw _).symm⟩, fun hwO => ?_⟩
      obtain ⟨v, hv, he⟩ := hON.subset ⟨hwO, ⟨⟨w, ball_subset_closedBall hw⟩, (hfw _).symm⟩⟩
      rw [← hfw v] at he
      rw [← hinj v.2 (ball_subset_closedBall hw) he] at hw
      exact (mem_ball_zero_iff.1 hw).ne hv
  have hopen : IsOpen (range a \ O) := by
    have : range a \ O = Oᶜ := Subset.antisymm (fun y hy => hy.2) fun y hy =>
      ⟨(hcov.symm.subset (mem_univ y)).resolve_left hy, hy⟩
    exact this ▸ hO.isOpen_compl
  have h0 : a ⟨0, mem_closedBall_self zero_le_one⟩ ∈ range a \ O :=
    himg ▸ ⟨0, mem_ball_self one_pos, hfw ⟨0, _⟩⟩
  have hsp : (range a \ O) ∩ (D.branchSet ∪ range D.mark) =
      {a ⟨0, mem_closedBall_self zero_le_one⟩} :=
    Subset.antisymm (fun y hy => hp.subset ⟨hy.1.1, hy.2⟩)
      (singleton_subset_iff.2 ⟨h0, (hp.symm.subset rfl).2⟩)
  obtain ⟨φ, hs, ht, hφ⟩ := exists_chart_of_injOn (isCompact_closedBall 0 1) hcont hinj
    isOpen_ball ball_subset_closedBall (himg ▸ hopen)
  refine ⟨hopen, himg ▸ (convex_ball 0 1).isPreconnected.image f
    (hcont.mono ball_subset_closedBall), hsp, φ, 1, {0}, hs.trans himg.symm, zero_le_one,
    isPreconnected_singleton, ht.subset, ?_, ?_⟩ <;> rw [hs.trans himg.symm, hsp, image_singleton,
      show φ (a ⟨0, mem_closedBall_self zero_le_one⟩) = 0 from
        (hfw ⟨0, mem_closedBall_self zero_le_one⟩) ▸ hφ 0 (mem_ball_self one_pos)]
  · rw [ht, Set.sdiff_self, empty_union]
  · exact inter_subset_left

/-- The open pieces at the two ends of a neck. -/
theorem IsNeck.exists_pieces {A : Bool → Set D.carrier} {N O : Set D.carrier}
    (hN : IsNeck D (A false) (A true) N) (hO : IsClosed O) (hcov : O ∪ N = univ)
    (hON : O ∩ N = A false ∪ A true) :
    ∃ P : Bool → Set D.carrier, (∀ b, IsOpen (P b) ∧ IsPreconnected (P b) ∧ P b ⊆ N \ O ∧
        IsPlanarRegion D (P b)) ∧
      N \ O ⊆ P false ∪ P true ∧ (∀ b, ∀ y ∈ A b, O ∪ P b ∈ 𝓝 y) ∧
      ((P false = P true ∧ Disjoint (P false) (D.branchSet ∪ range D.mark) ∧
          ∀ b, A b ⊆ closure (P false)) ∨
        ∃ p q, s(p, q) ∈ D.nodePairs ∧ Disjoint (P false) (P true) ∧
          P false ∩ (D.branchSet ∪ range D.mark) = {p} ∧
          P true ∩ (D.branchSet ∪ range D.mark) = {q}) := by
  classical
  obtain ⟨a, ha, rfl, ha0, ha1, hfree⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := hN
  · set K : Set ℂ := norm ⁻¹' Icc 1 2
    set V : Set ℂ := norm ⁻¹' Ioo 1 2
    set f : ℂ → D.carrier := fun w => a (Jordan.dir w, projIcc 0 1 zero_le_one (‖w‖ - 1))
    have hK0 : K ⊆ {0}ᶜ := fun w hw h => by
      rw [mem_singleton_iff.1 h] at hw
      simp [K] at hw
      linarith
    have hKc : IsCompact K := by
      refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
        (isClosed_Icc.preimage continuous_norm) fun w hw => ?_
      exact mem_closedBall_zero_iff.2 hw.2
    have hcont : ContinuousOn f K := a.continuous.comp_continuousOn
      ((Jordan.continuousOn_dir.mono hK0).prodMk (continuous_projIcc.comp_continuousOn
        (continuous_norm.sub continuous_const).continuousOn))
    have hval : ∀ w ∈ K, ((projIcc 0 1 zero_le_one (‖w‖ - 1) : I) : ℝ) = ‖w‖ - 1 := fun w hw => by
      rw [projIcc_of_mem _ ⟨by linarith [hw.1], by linarith [hw.2]⟩]
    have hinj : InjOn f K := fun v hv w hw he => by
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (ha he)
      have h3 : ‖v‖ = ‖w‖ := by
        have := congrArg Subtype.val h2
        rw [hval v hv, hval w hw] at this
        linarith
      rw [← norm_mul_dir v, ← norm_mul_dir w, h1, h3]
    have hsurj : ∀ (u : Circle) (t : I), f ((1 + (t : ℝ) : ℝ) * u) = a (u, t) ∧
        ‖((1 + (t : ℝ) : ℝ) : ℂ) * u‖ = 1 + t := fun u t => by
      have h1 : (0 : ℝ) < 1 + t := by linarith [t.2.1]
      have h2 : ‖((1 + (t : ℝ) : ℝ) : ℂ) * u‖ = 1 + t := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le]
      refine ⟨?_, h2⟩
      simp only [f, Jordan.dir_ofReal_mul h1, h2, add_sub_cancel_left]
      rw [projIcc_of_mem _ t.2]
    have hend : ∀ b : Bool, A b = a '' {w | w.2 = if b then 1 else 0} := fun b => by
      cases b <;> simp [ha0, ha1]
    have himg : range a \ O = f '' V := by
      ext y
      constructor
      · rintro ⟨⟨⟨u, t⟩, rfl⟩, hyO⟩
        refine ⟨_, ?_, (hsurj u t).1⟩
        show ‖_‖ ∈ Ioo _ _
        rw [(hsurj u t).2]
        have hmem : ∀ e : Bool, t = (if e then 1 else 0) → False := fun e he => by
          refine hyO (hON.symm.subset (?_ : a (u, t) ∈ A false ∪ A true)).1
          cases e
          exacts [Or.inl (hend false ▸ ⟨_, he, rfl⟩), Or.inr (hend true ▸ ⟨_, he, rfl⟩)]
        refine ⟨?_, ?_⟩
        · have : (0 : ℝ) < t := t.2.1.lt_of_ne fun h => hmem false (Subtype.ext h.symm)
          linarith
        · have : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => hmem true (Subtype.ext h)
          linarith
      · rintro ⟨w, hw, rfl⟩
        refine ⟨mem_range_self _, fun hwO => ?_⟩
        have hwK : w ∈ K := ⟨hw.1.le, hw.2.le⟩
        have := hON.subset ⟨hwO, mem_range_self _⟩
        rw [hend, hend] at this
        rcases this with ⟨x, hx, he⟩ | ⟨x, hx, he⟩ <;>
          have h := congrArg (fun q : I => (q : ℝ)) ((congrArg Prod.snd (ha he)).symm.trans hx) <;>
          simp only [hval w hwK] at h
        · simp at h
          linarith [hw.1]
        · simp at h
          linarith [hw.2]
    have hopen : IsOpen (range a \ O) := by
      have : range a \ O = Oᶜ := Subset.antisymm (fun y hy => hy.2) fun y hy =>
        ⟨(hcov.symm.subset (mem_univ y)).resolve_left hy, hy⟩
      exact this ▸ hO.isOpen_compl
    have hVK : V ⊆ K := preimage_mono Ioo_subset_Icc_self
    have hclos : ∀ b, A b ⊆ closure (range a \ O) := fun b => by
      rw [hend, himg]
      rintro _ ⟨⟨u, t⟩, (rfl : t = _), rfl⟩
      rw [← (hsurj u _).1]
      have hcl : closure V ⊆ K := closure_minimal hVK (isClosed_Icc.preimage continuous_norm)
      refine (hcont.mono hcl).image_closure ⟨_, ?_, rfl⟩
      let γ : ℝ → ℂ := fun t => ((1 + t : ℝ) : ℂ) * u
      have hγ : Continuous γ := by fun_prop
      refine closure_mono ?_ (mem_closure_image (f := γ) hγ.continuousAt
        (show ((if b then 1 else 0 : I) : ℝ) ∈ closure (Ioo (0 : ℝ) 1) by
          rw [closure_Ioo zero_ne_one]; exact Subtype.coe_prop _))
      rintro _ ⟨t, ht, rfl⟩
      show ‖γ t‖ ∈ Ioo _ _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1])]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨φ, hs, ht, -⟩ := exists_chart_of_injOn hKc hcont hinj
      (isOpen_Ioo.preimage continuous_norm) hVK (himg ▸ hopen)
    have hnil : φ.source ∩ (D.branchSet ∪ range D.mark) = ∅ :=
      (hfree.mono_left (hs.trans himg.symm ▸ sdiff_subset)).inter_eq
    refine ⟨fun _ => range a \ O, fun _ => ⟨hopen, himg ▸ ?_, Subset.rfl, φ, 2, closedBall 0 1,
      hs.trans himg.symm, zero_le_two, (convex_closedBall 0 1).isPreconnected, ?_, ?_, ?_⟩,
      subset_union_left, fun _ y _ => ?_, Or.inl ⟨rfl, hfree.mono_left sdiff_subset, hclos⟩⟩
    · exact (isPreconnected_norm_preimage ordConnected_Ioo
        fun t ht => zero_le_one.trans ht.1.le).image f (hcont.mono hVK)
    · rw [ht]
      exact fun w hw => mem_ball_zero_iff.2 hw.2
    · rw [ht, hnil, image_empty, union_empty]
      exact fun w hw => mem_closedBall_zero_iff.2 (not_lt.1 fun h =>
        hw.2 ⟨h, mem_ball_zero_iff.1 hw.1⟩)
    · rw [ht, hnil, image_empty]
      exact fun w hw => absurd hw.2.1 (not_lt.2 (mem_closedBall_zero_iff.1 hw.1))
    · rw [union_sdiff_self, hcov]
      exact Filter.univ_mem
  · have hAP : A false ⊆ P := by
      obtain ⟨a, -, rfl, e, -⟩ := hP
      exact e ▸ image_subset_range _ _
    have hBQ : A true ⊆ Q := by
      obtain ⟨a, -, rfl, e, -⟩ := hQ
      exact e ▸ image_subset_range _ _
    have hmem : ∀ {y}, y ∈ P ∪ Q → y ∈ O → y ∈ A false ∨ y ∈ A true := fun {y} h hy =>
      hON.subset ⟨hy, h⟩
    have hOP : (O ∪ Q) ∩ P = A false := by
      refine Subset.antisymm ?_ fun y hy => ⟨Or.inl (hON.symm.subset (Or.inl hy)).1, hAP hy⟩
      rintro y ⟨hyO | hyQ, hyP⟩
      · exact (hmem (Or.inl hyP) hyO).resolve_right fun h => disjoint_left.1 hPQ hyP (hBQ h)
      · exact absurd hyQ (disjoint_left.1 hPQ hyP)
    have hOQ : (O ∪ P) ∩ Q = A true := by
      refine Subset.antisymm ?_ fun y hy => ⟨Or.inl (hON.symm.subset (Or.inr hy)).1, hBQ hy⟩
      rintro y ⟨hyO | hyP, hyQ⟩
      · exact (hmem (Or.inr hyQ) hyO).resolve_left fun h => disjoint_left.1 hPQ (hAP h) hyQ
      · exact absurd hyQ (disjoint_left.1 hPQ hyP)
    obtain ⟨h1, h2, h3, h4⟩ := hP.exists_piece (hO.union hQ.isCompact.isClosed)
      (by rw [← hcov]; ac_rfl) hOP
    obtain ⟨g1, g2, g3, g4⟩ := hQ.exists_piece (hO.union hP.isCompact.isClosed)
      (by rw [← hcov]; ac_rfl) hOQ
    refine ⟨fun b => bif b then Q \ (O ∪ P) else P \ (O ∪ Q), Bool.forall_bool.2 ⟨⟨h1, h2,
      fun y hy => ⟨Or.inl hy.1, fun h => hy.2 (Or.inl h)⟩, h4⟩, ⟨g1, g2,
      fun y hy => ⟨Or.inr hy.1, fun h => hy.2 (Or.inl h)⟩, g4⟩⟩, ?_, Bool.forall_bool.2 ⟨?_, ?_⟩,
      Or.inr ⟨p, q, hpq, hPQ.mono sdiff_subset sdiff_subset, h3, g3⟩⟩
    · rintro y ⟨hy | hy, hyO⟩
      · exact Or.inl ⟨hy, fun h => h.elim hyO fun h' => disjoint_left.1 hPQ hy h'⟩
      · exact Or.inr ⟨hy, fun h => h.elim hyO fun h' => disjoint_left.1 hPQ h' hy⟩
    · intro y hy
      filter_upwards [hQ.isCompact.isClosed.isOpen_compl.mem_nhds
        (disjoint_left.1 hPQ (hAP hy))] with w hw
      rcases hcov.symm.subset (mem_univ w) with h | h | h
      exacts [Or.inl h, (em (w ∈ O)).imp id fun h' => ⟨h, fun hc => hc.elim h' hw⟩, absurd h hw]
    · intro y hy
      filter_upwards [hP.isCompact.isClosed.isOpen_compl.mem_nhds
        (disjoint_right.1 hPQ (hBQ hy))] with w hw
      rcases hcov.symm.subset (mem_univ w) with h | h | h
      exacts [Or.inl h, absurd h hw, (em (w ∈ O)).imp id fun h' => ⟨h, fun hc => hc.elim h' hw⟩]

/-- Open pieces, one at each branch and mark of `C`, of a curve `D` nearly within `C` by `h`. -/
structure IsPieceSystem (C D : StableNodalCurve g n)
    (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ) (r : ℝ)
    (h : C.carrier → D.carrier) (piece : (Fin C.nodes × Bool) ⊕ Fin n → Set D.carrier) :
    Prop where
  /-- They and the core are a cut. -/
  cut : IsCutBy (specialPoint C) z r (D.branchSet ∪ range D.mark) h piece univ
  /-- A piece is open. -/
  isOpen_piece : ∀ s, IsOpen (piece s)
  /-- A piece is planar. -/
  isPlanarRegion : ∀ s, IsPlanarRegion D (piece s)
  /-- Core and pieces cover the curve. -/
  cover : h '' core z r ∪ ⋃ s, piece s = univ
  /-- Only the two pieces of a node may meet. -/
  eq_or_eq : ∀ {s t}, (piece s ∩ piece t).Nonempty → t = s ∨ t = otherEnd s
  /-- Meeting pieces are equal. -/
  eq_of_meet : ∀ {s t}, (piece s ∩ piece t).Nonempty → piece t = piece s
  /-- The piece at a mark has that mark as its special point. -/
  mark : ∀ i, piece (.inr i) ∩ (D.branchSet ∪ range D.mark) = {D.mark i}
  /-- The pieces of a node are one annulus or discs round the two branches of a node. -/
  node : ∀ k b, (piece (.inl (k, b)) = piece (.inl (k, !b)) ∧
      Disjoint (piece (.inl (k, b))) (D.branchSet ∪ range D.mark)) ∨
    ∃ p q, s(p, q) ∈ D.nodePairs ∧ piece (.inl (k, b)) ∩ (D.branchSet ∪ range D.mark) = {p} ∧
      piece (.inl (k, !b)) ∩ (D.branchSet ∪ range D.mark) = {q}

variable {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ} {r ε : ℝ}
  {h : C.carrier → D.carrier}

/-- A map of almost zero dilatation is open. -/
theorem HasDilatationLE.map_nhds {U K : Set C.carrier} (hU : IsOpen U) (hKU : K ⊆ U)
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U) (hd : HasDilatationLE h K ε) :
    ∀ x ∈ K, Filter.map h (𝓝 x) = 𝓝 (h x) := fun x hx =>
  Manifold.map_nhds_eq_of_bijective_mfderiv (hh.contMDiffAt (hU.mem_nhds (hKU hx)))
    (hd x hx _ rfl).1

/-- **A curve nearly within a stable curve has a system of pieces.** -/
theorem IsNearlyWithinBy.exists_isPieceSystem (hz : IsCoordinateSystem (specialPoint C) z)
    (hr : 0 < r) (hr1 : r < 1) (hD : IsNearlyWithinBy z r ε D h) :
    ∃ piece, IsPieceSystem C D z r h piece := by
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcover⟩ := hD
  set part := Sum.elim neck cap
  set idx : (Fin C.nodes × Bool) ⊕ Fin n → Fin C.nodes ⊕ Fin n := Sum.map Prod.fst id
  have hpart : ∀ j, IsClosed (part j) := fun j => by
    cases j with
    | inl k => exact (hneck k).1.isCompact.isClosed
    | inr i => exact (hcap i).1.isCompact.isClosed
  have hcore : IsClosed (h '' core z r) :=
    ((hz.isClosed_core hr1.le).isCompact.image_of_continuousOn
      (hh.continuousOn.mono hKU)).isClosed
  set O : Fin C.nodes ⊕ Fin n → Set D.carrier := fun j =>
    h '' core z r ∪ ⋃ j' ∈ ({j}ᶜ : Set _), part j'
  have hO : ∀ j, IsClosed (O j) := fun j =>
    hcore.union ((toFinite _).isClosed_biUnion fun j' _ => hpart j')
  have hOcov : ∀ j, O j ∪ part j = univ := fun j => eq_univ_of_forall fun y => by
    obtain ⟨j', hj'⟩ | hy : (∃ j', y ∈ part j') ∨ y ∈ h '' core z r := by
      obtain (hy | hy) | hy := hcover.symm.subset (mem_univ y)
      · exact Or.inr hy
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
        exact Or.inl ⟨.inl k, hk⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact Or.inl ⟨.inr i, hi⟩
    · by_cases e : j' = j
      exacts [Or.inr (e ▸ hj'), Or.inl (Or.inr (mem_biUnion e hj'))]
    · exact Or.inl (Or.inl hy)
  have hOpart : ∀ j, O j ∩ part j = part j ∩ h '' core z r := fun j => by
    refine Subset.antisymm ?_ fun y hy => ⟨Or.inl hy.2, hy.1⟩
    rintro y ⟨hy | hy, hyj⟩
    · exact ⟨hyj, hy⟩
    · obtain ⟨j', hj', hy'⟩ := mem_iUnion₂.1 hy
      exact absurd hyj (disjoint_left.1 (hdisj hj') hy')
  choose P hP hPcov hPnhds hPnode using fun k => IsNeck.exists_pieces
    (A := fun b => h '' rim (z (.inl (k, b))) r) (hneck k).1 (hO (.inl k)) (hOcov (.inl k))
    ((hOpart (.inl k)).trans (hneck k).2)
  have hC := fun i => (hcap i).1.exists_piece (hO (.inr i)) (hOcov (.inr i))
    ((hOpart (.inr i)).trans (hcap i).2)
  set piece : (Fin C.nodes × Bool) ⊕ Fin n → Set D.carrier :=
    Sum.elim (fun kb => P kb.1 kb.2) fun i => cap i \ O (.inr i)
  have hsub : ∀ s, piece s ⊆ part (idx s) \ O (idx s) := fun s => by
    obtain ⟨k, b⟩ | i := s
    exacts [(hP k b).2.2.1, Subset.rfl]
  have hnode : ∀ k b, (piece (.inl (k, b)) = piece (.inl (k, !b)) ∧
      Disjoint (piece (.inl (k, b))) (D.branchSet ∪ range D.mark) ∧
      h '' rim (z (.inl (k, !b))) r ⊆ closure (piece (.inl (k, b)))) ∨
    ∃ p q, s(p, q) ∈ D.nodePairs ∧ piece (.inl (k, b)) ∩ (D.branchSet ∪ range D.mark) = {p} ∧
      piece (.inl (k, !b)) ∩ (D.branchSet ∪ range D.mark) = {q} := fun k b => by
    rcases hPnode k with ⟨e, hd, hcl⟩ | ⟨p, q, hpq, -, hp, hq⟩ <;> cases b
    · exact Or.inl ⟨e, hd, hcl true⟩
    · exact Or.inl ⟨e.symm, by simpa [piece, ← e] using hd, by simpa [piece, ← e] using hcl false⟩
    · exact Or.inr ⟨p, q, hpq, hp, hq⟩
    · exact Or.inr ⟨q, p, by rwa [Sym2.eq_swap], hq, hp⟩
  have hor : ∀ {s t}, (piece s ∩ piece t).Nonempty → t = s ∨ t = otherEnd s := by
    rintro s t ⟨y, hys, hyt⟩
    have e : idx s = idx t := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (hsub s hys).1 (hsub t hyt).1
    obtain ⟨k, b⟩ | i := s <;> obtain ⟨l, c⟩ | j := t <;>
      simp only [idx, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at e
    · subst e
      cases b <;> cases c <;> simp [otherEnd]
    · exact Or.inl (e ▸ rfl)
  refine ⟨piece, ⟨⟨hz, hr, hr1, hh.continuousOn.mono hKU, hinj.mono hKU,
    hdil.map_nhds hU hKU hh, hfree, fun s => ?_, fun s => ?_, fun s y hy => ?_, fun s _ => ?_⟩,
    fun s => ?_, fun s => ?_, ?_, fun {s t} hst => hor hst, fun {s t} hst => ?_,
    fun i => (hC i).2.2.1, fun k b => ?_⟩⟩
  · obtain ⟨k, b⟩ | i := s
    exacts [(hP k b).2.1, (hC i).2.1]
  · exact disjoint_left.2 fun w hw hwc => (hsub s hw).2 (Or.inl hwc)
  · have hy0 : y ∈ part (idx s) ∧ O (idx s) ∪ piece s ∈ 𝓝 y := by
      obtain ⟨k, b⟩ | i := s
      · refine ⟨((hneck k).2.symm.subset ?_).1, hPnhds k b y hy⟩
        cases b
        exacts [Or.inl hy, Or.inr hy]
      · refine ⟨((hcap i).2.symm.subset hy).1, ?_⟩
        show O (.inr i) ∪ cap i \ O (.inr i) ∈ 𝓝 y
        rw [union_sdiff_self, show O (.inr i) ∪ cap i = univ from hOcov (.inr i)]
        exact Filter.univ_mem
    have hcl : IsClosed ((⋃ j ∈ ({idx s}ᶜ : Set _), part j) ∪
        ⋃ c ∈ ({ConnectedComponents.mk (specialPoint C s)}ᶜ : Set _), h '' cell z r c) :=
      ((toFinite _).isClosed_biUnion fun j _ => hpart j).union
        ((toFinite _).isClosed_biUnion fun c _ =>
          ((hz.isCompact_cell hr1.le c).image_of_continuousOn
            (hh.continuousOn.mono (inter_subset_left.trans hKU))).isClosed)
    have hyF : y ∉ (⋃ j ∈ ({idx s}ᶜ : Set _), part j) ∪
        ⋃ c ∈ ({ConnectedComponents.mk (specialPoint C s)}ᶜ : Set _), h '' cell z r c := by
      rintro (hyF | hyF)
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyF
        exact disjoint_left.1 (hdisj hj) hyj hy0.1
      · obtain ⟨c, hc, x, hx, rfl⟩ := mem_iUnion₂.1 hyF
        obtain ⟨x', hx', he⟩ := hy
        have hx'' := hz.rim_subset_cell hr.le hr1.le s hx'
        obtain rfl := hinj (hKU hx''.1) (hKU hx.1) he
        exact hc (hx.2.symm.trans hx''.2)
    filter_upwards [hy0.2, hcl.isOpen_compl.mem_nhds hyF] with w hw hwF
    rcases hw with (⟨x, hx, rfl⟩ | hw) | hw
    · refine Or.inl ⟨x, ⟨hx, ?_⟩, rfl⟩
      by_contra hne
      exact hwF (Or.inr (mem_biUnion hne ⟨x, ⟨hx, rfl⟩, rfl⟩))
    · exact absurd (Or.inl hw) hwF
    · exact Or.inr hw
  · obtain ⟨k, b⟩ | i := s
    · rcases hnode k b with ⟨-, -, hcl⟩ | ⟨p, q, -, hp, -⟩
      · exact Or.inr ⟨.inl (k, !b), by simp, hcl⟩
      · exact Or.inl ⟨p, hp.symm.subset rfl⟩
    · exact Or.inl ⟨D.mark i, (hC i).2.2.1.symm.subset rfl⟩
  · obtain ⟨k, b⟩ | i := s
    exacts [(hP k b).1, (hC i).1]
  · obtain ⟨k, b⟩ | i := s
    exacts [(hP k b).2.2.2, (hC i).2.2.2]
  · refine eq_univ_of_forall fun y => ?_
    by_cases hyc : y ∈ h '' core z r
    · exact Or.inl hyc
    obtain (hy | hy) | hy := hcover.symm.subset (mem_univ y)
    · exact absurd hy hyc
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      have hyO : y ∉ O (.inl k) := fun h' => hyc ((hOpart (.inl k)).subset ⟨h', hk⟩).2
      rcases hPcov k ⟨hk, hyO⟩ with h' | h'
      exacts [Or.inr (mem_iUnion.2 ⟨.inl (k, false), h'⟩),
        Or.inr (mem_iUnion.2 ⟨.inl (k, true), h'⟩)]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2
        ⟨.inr i, hi, fun h' => hyc ((hOpart (.inr i)).subset ⟨h', hi⟩).2⟩)
  · rcases hor hst with rfl | rfl
    · rfl
    obtain ⟨k, b⟩ | i := s
    · rcases hPnode k with ⟨e, -⟩ | ⟨_, _, -, hd, -⟩
      · cases b
        exacts [e.symm, e]
      · obtain ⟨y, hy, hy'⟩ := hst
        cases b
        exacts [absurd hy' (disjoint_left.1 hd hy), absurd hy (disjoint_left.1 hd hy')]
    · rfl
  · exact (hnode k b).imp_left fun h' => ⟨h'.1, h'.2.1⟩

/-- **No component of a core goes into a planar region.** -/
theorem IsCutBy.not_image_cell_subset_of_isPlanarRegion {C' : StableNodalCurve g n}
    {piece : (Fin C'.nodes × Bool) ⊕ Fin n → Set D.carrier}
    {w : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ}
    {h' : C'.carrier → D.carrier}
    (hh : IsCutBy (specialPoint C') w r (D.branchSet ∪ range D.mark) h' piece univ)
    {W : Set D.carrier} (hW : IsPlanarRegion D W) (c : ConnectedComponents C'.carrier) :
    ¬ h' '' cell w r c ⊆ W := by
  have := C'.compactSpace
  have : LocallyConnectedSpace C'.carrier := ChartedSpace.locallyConnectedSpace ℂ C'.carrier
  obtain ⟨φ, R, H, rfl, hR, hH, hT, hcov, hHT⟩ := hW
  exact hh.not_image_cell_subset (three_le_ncard_specialPoint C') hR hH hT hcov hHT

end StableMappingClass.Moduli

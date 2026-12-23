import Canon.Lemmas.Links3.Hopf.UniversalLinkInvariant
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.LinkBeads
import Canon.Other.Proofs.Lemmas.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.QuantumInvariant.Hennings.Basic
import Canon.Published3.Hopf.UniversalLinkInvariant

/-!
# The universal invariant of links

`Canon.beadElement` computes the universal invariant of a link from a closed path of directed slices
whose circles are taken in some order, `Published3.universalLinkInvariant` from a word of rows of
elementary pieces with one starting point on each component. Both divide the products of the beads
by the adjoint action. When the word draws the path of slices the two invariants agree, for every
order of the circles and for all starting points on them, and every word with starting points arises
in this way. So do the values of an ad-invariant functional on the two invariants.

## Main results

* `Published3.Links.UniversalLinkInvariant.beadElement_eq_of_draws`: the universal invariants agree.
* `Published3.Links.UniversalLinkInvariant.exists_beadElement_eq`: every word with starting points
  gives the universal invariant of a path of slices.
* `Published3.Links.UniversalLinkInvariant.adInvariantEvaluation_eq_of_draws`: the values under an
  ad-invariant functional agree.
-/

noncomputable section

namespace Published3.Links.UniversalLinkInvariant

open Canon.BeadCalculus Canon.SlicedTangle Canon.SlicedTangle.StrandTrace
open Diagram Diagram.Sliced DirectedStrands LinkBeads
open scoped TensorProduct

universe u₁ u₂

variable {w : List (List Elementary)} {m n : ℕ} {g : Fin m → ℕ × Bool × ℕ}
  {g' : Fin n → ℕ × Bool × ℕ}

/-- The number of entries with a property in a concatenation of lists. -/
private theorem countP_flatten_ofFn {α : Type*} (p : α → Bool) (f : Fin n → List α) :
    (List.ofFn f).flatten.countP p = ∑ i, (f i).countP p := by
  rw [List.countP_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Other starting points on the same components, in another order. -/
private theorem isStart_of_mem (hw : IsSliced w 0 0) (hg : IsStart w g) (ord : Fin n ≃ Fin m)
    (h : ∀ i, g' i ∈ orbit w (g (ord i))) : IsStart w g' := by
  refine ⟨fun i => hg.isEnd_of_mem hw _ _ (h i), fun y hy => ?_⟩
  rw [countP_flatten_ofFn, ← hg.countP_eq_one y hy, countP_flatten_ofFn, ← ord.sum_comp]
  exact Finset.sum_congr rfl fun i _ => ((hg.isEnd _).orbit_perm hw (h i)).countP_eq _

/-- Other starting points on the same components, in another order, change only the order of the
factors of the tensor of beads under a linear map that does not see cyclic permutations. -/
theorem map_componentProducts_eq_reindex {k H M : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] (R : H ⊗[k] H) (v : H) {f : H →ₗ[k] M}
    (hf : ∀ x y, f (x * y) = f (y * x)) (hw : IsSliced w 0 0) (hg : IsStart w g)
    (ord : Fin n ≃ Fin m) (h : ∀ i, g' i ∈ orbit w (g (ord i))) :
    PiTensorProduct.map (fun _ => f) (BeadDecoration.componentProducts k R v w g') =
      PiTensorProduct.reindex k (fun _ : Fin m => M) ord.symm
        (PiTensorProduct.map (fun _ => f) (BeadDecoration.componentProducts k R v w g)) := by
  have hg' := isStart_of_mem hw hg ord h
  refine BeadDecoration.map_eq_map (M := ⨂[k] _ : Fin n, M) R _
    (o := fun i => orbit w (g' i)) (o' := fun i => orbit w (g i)) (hg'.isEnd_of_mem hw)
    hg'.countP_eq_one (hg.isEnd_of_mem hw) hg.countP_eq_one _
    ((PiTensorProduct.reindex k (fun _ : Fin m => M) ord.symm).toLinearMap ∘ₗ
      PiTensorProduct.map _) fun φ => ?_
  rw [PiTensorProduct.map_tprod, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (PiTensorProduct.reindex_tprod (R := k)
    (s := fun _ : Fin m => M) ord.symm _).symm
  rw [Equiv.symm_symm]
  obtain ⟨hnd, -, hout, hlast, -⟩ := (hg.isEnd (ord i)).orbit_closed hw
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (h i)
  rw [orbit_rotate w l₁ l₂ (g (ord i)) (g' i) hl hnd hout hlast, hl]
  simp only [BeadDecoration.code, List.flatMap_append, List.reverse_append, List.map_append,
    List.prod_append]
  exact hf _ _

/-- For one starting point on each component, the universal invariant of a link comes from the
products of the beads on its components. -/
theorem universalLinkInvariant_eq_of_isStart {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (R : H ⊗[k] H) (v : H) {b t : ℕ} (hw : IsSliced w b t) (hg : IsStart w g) :
    universalLinkInvariant k R v w g = PiTensorProduct.map (fun _ => universalQuantumTrace k H ∘ₗ
      LinearMap.mulLeft k (Ring.inverse (Hopf.balancingElement k R v)))
      (BeadDecoration.componentProducts k R v w g) := by
  rw [BeadDecoration.universalLinkInvariant_eq,
    StrandProducts.strandProducts_eq_of_countP R v (hg.isEnd_of_mem hw) hg.countP_eq_one]

/-- Other starting points on the same components, in another order, change only the order of the
factors of the universal invariant. -/
theorem universalLinkInvariant_eq_reindex {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} {v : H} (hv : Canon.IsRibbonElement R v) (hw : IsSliced w 0 0) (hg : IsStart w g)
    (ord : Fin n ≃ Fin m) (h : ∀ i, g' i ∈ orbit w (g (ord i))) :
    universalLinkInvariant k R v w g' =
      PiTensorProduct.reindex k (fun _ : Fin m => H ⧸ adjointRelations k H) ord.symm
        (universalLinkInvariant k R v w g) := by
  have hv' := SharedLemmasB.isRibbonElement_iff.1 hv
  rw [universalLinkInvariant_eq_of_isStart R v hw hg,
    universalLinkInvariant_eq_of_isStart R v hw (isStart_of_mem hw hg ord h)]
  refine map_componentProducts_eq_reindex R v (fun x y => ?_) hw hg ord h
  rw [hv'.ringInverse_balancingElement, Hopf.balancingElement_eq_balancedElement hv']
  exact Canon.universalQuantumTrace_cyclic (Canon.isPivotalElement_balancedElement hv) x y

/-- The classes on the circles are the universal invariant for suitable starting points. -/
private theorem componentTensor_eq {κ : Type*} {d : Canon.SlicedTangle κ (NoCoupon κ) [] []}
    {g : Fin d.strandTrace.numPieces → ℕ × Bool × ℕ} {k H : Type*} [CommRing k] [Ring H]
    [HopfAlgebra k H] {R : H ⊗[k] H} {v : H} (hv : Canon.IsRibbonElement R v)
    (hw : IsSliced w 0 0) (hg : IsStart w g) (h : PiTensorProduct.map (fun _ => readFrom 0)
      (decorate (legBead k) (crossingElement hv) (cupBead hv) (capBead hv) d) =
        BeadDecoration.componentProducts k R v w g) :
    Canon.componentTensor hv d = universalLinkInvariant k R v w g := by
  have hv' := SharedLemmasB.isRibbonElement_iff.1 hv
  rw [universalLinkInvariant_eq_of_isStart R v hw hg, ← h, hv'.ringInverse_balancingElement,
    Hopf.balancingElement_eq_balancedElement hv']
  exact LinearMap.congr_fun (PiTensorProduct.map_comp
    (fun _ : Fin d.strandTrace.numPieces => universalQuantumTrace k H ∘ₗ
      LinearMap.mulLeft k (HopfAlgebra.antipode k (Canon.balancedElement hv)))
    fun _ => readFrom 0) (wordTensor hv d)

/-- **Universal invariants of links agree.** Let the word `w` draw the closed sliced diagram `d`.
Then there is one starting point on each component of `w`, numbered as the circles of `d`, such that
for every order `ord` of the circles and for all starting points on them, taken in this order, the
universal invariant of `d` for a ribbon Hopf algebra is that of the word. -/
theorem beadElement_eq_of_draws {κ : Type*} (d : Canon.SlicedTangle κ (NoCoupon κ) [] [])
    (h : Draws w (d.colourStrands fun _ => ())) :
    ∃ g : Fin d.numComponents → ℕ × Bool × ℕ, IsStart w g ∧
      ∀ {n : ℕ} (ord : Fin n ≃ Fin d.numComponents) (g' : Fin n → ℕ × Bool × ℕ),
        (∀ i, g' i ∈ orbit w (g (ord i))) → ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H]
          [HopfAlgebra k H] {R : H ⊗[k] H} {v : H} (hv : Canon.IsRibbonElement R v),
          Canon.beadElement hv d ord = universalLinkInvariant k R v w g' := by
  obtain ⟨g, hg, hf⟩ := exists_componentProducts_eq.{u₁, u₂} d h
  refine ⟨g, hg, fun {n} ord g' hg' {k H} _ _ _ {R v} hv => ?_⟩
  exact (congrArg (PiTensorProduct.reindex k _ ord.symm)
    (componentTensor_eq hv h.1 hg (hf hv))).trans (universalLinkInvariant_eq_reindex hv h.1 hg ord hg').symm

section Directions

/-- The directions in which the strands followed from the ends `g` pass the lines between the
rows. -/
private def direction (w : List (List Elementary)) (g : Fin m → ℕ × Bool × ℕ) (x : ℕ × ℕ) :
    Canon.TangleEnd Unit :=
  ((), decide (∃ i, (x.1 - 1, false, x.2) ∈ orbit w (g i)))

/-- An end is met on one side of a line exactly when it is not met on the other. -/
private theorem exists_mem_cross_iff (hw : IsSliced w 0 0) (hg : IsStart w g) {y : ℕ × Bool × ℕ}
    (hy : IsEnd w y) :
    (∃ i, y ∈ orbit w (g i)) ↔ ¬ ∃ i, Sliced.cross y ∈ orbit w (g i) := by
  constructor
  · rintro ⟨i, hi⟩
    -- the entrance before `y` on its walk leaves its piece at the end opposite to `y`
    obtain ⟨-, hE, -, hlast, -⟩ := hy.orbit_closed hw
    obtain ⟨u, hu, hnext⟩ := Option.map_eq_some_iff.1 hlast
    have hu' := List.mem_of_getLast? hu
    have hexit : Sliced.exit w u = Sliced.cross y := by
      rw [← hnext]
      exact ((hE u hu').exit.cross_cross hw).symm
    rw [← hexit, ← hg.exists_mem_iff (hE u hu')]
    exact ⟨i, ((hg.isEnd i).orbit_perm hw hi).mem_iff.1 hu'⟩
  · intro h
    by_contra hne
    rw [hg.exists_mem_iff hy, not_not] at hne
    obtain ⟨i, hi⟩ := hne
    have := (hg.isEnd i).next_mem_orbit hw hi
    rw [Sliced.next, hy.exit_exit] at this
    exact h ⟨i, this⟩

/-- The strands enter a piece where they are directed into it. -/
private theorem direction_eq_not_iff (hw : IsSliced w 0 0) (hg : IsStart w g) {P : Piece}
    (hP : P.Mem w) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    (direction w g (P.pointOf side loc)).2 = (!side) ↔ ∃ i, P.endOf side loc ∈ orbit w (g i) := by
  cases side
  · simp [direction, Piece.pointOf, Piece.lowerPoint, Piece.endOf]
  · rw [exists_mem_cross_iff hw hg (hP.isEnd hl)]
    simp [direction, Piece.pointOf, Piece.upperPoint, Piece.endOf, Sliced.cross]

/-- The directions fit the pieces. -/
private theorem oriented_direction (hw : IsSliced w 0 0) (hg : IsStart w g) {P : Piece}
    (hP : P.Mem w) : P.Oriented (direction w g) := by
  have key : ∀ (side : Bool) (loc : ℕ), loc < P.kind.ends side →
      (P.kind.through (side, loc)).2 < P.kind.ends (P.kind.through (side, loc)).1 →
      ((direction w g (P.pointOf side loc)).2 = (!side) ↔
        (direction w g (P.pointOf (P.kind.through (side, loc)).1
          (P.kind.through (side, loc)).2)).2 = (P.kind.through (side, loc)).1) := by
    intro side loc hl hl'
    rw [direction_eq_not_iff hw hg hP hl, hg.exists_mem_iff (hP.isEnd hl), hP.exit_endOf hl,
      ← direction_eq_not_iff hw hg hP hl']
    simp
  obtain ⟨j, l, e, r⟩ := P
  cases e
  case id =>
    have := key false 0 (by simp [Elementary.ends]) (by simp [Elementary.ends, Elementary.through])
    exact Prod.ext rfl (Bool.eq_iff_iff.2 (by simpa [Piece.pointOf, Elementary.through] using this))
  case max =>
    have := key false 0 (by simp [Elementary.ends]) (by simp [Elementary.ends, Elementary.through])
    refine Prod.ext rfl (Bool.eq_iff_iff.2 ?_)
    simp [Piece.pointOf, Elementary.through] at this
    simp [Canon.TangleEnd.flip, this]
  case min =>
    have := key true 0 (by simp [Elementary.ends]) (by simp [Elementary.ends, Elementary.through])
    refine Prod.ext rfl (Bool.eq_iff_iff.2 ?_)
    simp [Piece.pointOf, Elementary.through] at this
    simp [Canon.TangleEnd.flip, this]
  all_goals
    have h₀ := key false 0 (by simp [Elementary.ends])
      (by simp [Elementary.ends, Elementary.through])
    have h₁ := key false 1 (by simp [Elementary.ends])
      (by simp [Elementary.ends, Elementary.through])
    exact ⟨Prod.ext rfl (Bool.eq_iff_iff.2 (by simpa [Piece.pointOf, Elementary.through] using h₀)),
      Prod.ext rfl (Bool.eq_iff_iff.2 (by simpa [Piece.pointOf, Elementary.through] using h₁))⟩

/-- Starting points on the same components differ by an order of the components. -/
private theorem exists_equiv (hw : IsSliced w 0 0) (hg : IsStart w g) (hg' : IsStart w g')
    (h : ∀ i, ∃ j, g' i ∈ orbit w (g j)) :
    ∃ ord : Fin n ≃ Fin m, ∀ i, g' i ∈ orbit w (g (ord i)) := by
  choose ord hord using h
  have hmem : ∀ i, g' i ∈ orbit w (g' i) := fun i => ((hg'.isEnd i).orbit_closed hw).2.2.2.2
  have hperm := fun i => (hg.isEnd _).orbit_perm hw (hord i)
  refine ⟨Equiv.ofBijective ord ⟨fun i j hij => ?_, fun j => ?_⟩, hord⟩
  · refine hg'.eq_of_mem hw (hmem i) ((hperm j).mem_iff.2 ?_)
    rw [← hij]
    exact hord i
  · have hj : g j ∈ orbit w (g j) := ((hg.isEnd j).orbit_closed hw).2.2.2.2
    by_cases h : ∃ i, g j ∈ orbit w (g' i)
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, hg.eq_of_mem hw ((hperm i).mem_iff.1 hi) hj⟩
    · exfalso
      rw [hg'.exists_mem_iff (hg.isEnd j), not_not] at h
      obtain ⟨i, hi⟩ := h
      exact (hg.exists_mem_iff (hg.isEnd j)).1 ⟨j, hj⟩ ⟨_, (hperm i).mem_iff.1 hi⟩

/-- Every word of a link with one starting point on each component draws a closed sliced diagram
whose universal invariant, for a suitable order of its circles, is that of the word. -/
theorem exists_beadElement_eq (hw : IsSliced w 0 0) (hg : IsStart w g) :
    ∃ (d : Canon.SlicedTangle Unit (NoCoupon Unit) [] []) (ord : Fin m ≃ Fin d.numComponents),
      Draws w d ∧ ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [HopfAlgebra k H]
        {R : H ⊗[k] H} {v : H} (hv : Canon.IsRibbonElement R v),
        Canon.beadElement hv d ord = universalLinkInvariant k R v w g := by
  have ho : ∀ P ∈ wordPieces 0 w, P.Oriented (direction w g) := fun P hP =>
    oriented_direction hw hg (mem_of_mem_wordPieces hP)
  let d : Canon.SlicedTangle Unit (NoCoupon Unit) [] [] :=
    ⟨toSlices (direction w g) (wordPieces 0 w),
      isPath_toSlices (isPieceChain_wordPieces w 0 0 0 hw) ho⟩
  have hd : toSlices (direction w g) (wordPieces 0 w) =
      d.slices.map (Slice.colourStrands fun _ => ()) := by
    refine (List.map_id _).symm.trans (List.map_congr_left fun y _ => ?_)
    have hid : (Prod.map (fun _ => ()) _root_.id : Canon.TangleEnd Unit → Canon.TangleEnd Unit) =
        _root_.id := rfl
    obtain ⟨l, g, r⟩ := y
    cases g with
    | coupon box => exact nomatch box
    | _ => simp [Slice.colourStrands, Generator.colourStrands, hid]
  obtain ⟨g₀, hg₀, hmem, hf⟩ :=
    exists_componentProducts_eq_of_oriented.{u₁, u₂} (s := []) hw ho rfl d hd
  obtain ⟨ord, hord⟩ := exists_equiv hw hg₀ hg fun i => by
    obtain ⟨P, side, loc, hP, hl, hi⟩ := (hg.isEnd i).exists_piece_endOf
    refine hmem _ (List.mem_flatMap.2
      ⟨P, by simpa using mem_wordPieces_of_getElem? (j := 0) hP, ?_⟩)
    rw [hi]
    refine endOf_mem_entrances (ho P (by simpa using mem_wordPieces_of_getElem? (j := 0) hP)) hl
      ((direction_eq_not_iff hw hg hP hl).2 ⟨i, ?_⟩)
    rw [← hi]
    exact ((hg.isEnd i).orbit_closed hw).2.2.2.2
  refine ⟨d, ord, ⟨hw, direction w g, ho, rfl, rfl⟩, fun {k H} _ _ _ {R v} hv => ?_⟩
  exact (congrArg (PiTensorProduct.reindex k _ ord.symm)
    (componentTensor_eq hv hw hg₀ (hf hv))).trans (universalLinkInvariant_eq_reindex hv hw hg₀ ord hord).symm

end Directions

section Evaluation

/-- A linear form in every factor does not see the order of the factors. -/
theorem piTensorForm_reindex {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (f : M →ₗ[k] k) (ord : Fin n ≃ Fin m) (x : ⨂[k] _ : Fin m, M) :
    Hopf.piTensorForm k (fun _ => f) (PiTensorProduct.reindex k (fun _ => M) ord.symm x) =
      Hopf.piTensorForm k (fun _ => f) x := by
  refine LinearMap.congr_fun (f := Hopf.piTensorForm k (fun _ => f) ∘ₗ
    (PiTensorProduct.reindex k (fun _ => M) ord.symm).toLinearMap) (PiTensorProduct.ext ?_) x
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine (congrArg _ (PiTensorProduct.reindex_tprod (R := k) (s := fun _ : Fin m => M) ord.symm
    y)).trans ?_
  rw [Hopf.piTensorForm_tprod, Hopf.piTensorForm_tprod]
  exact ord.prod_comp fun i => f (y i)

/-- **Values of links agree.** Let the word `w` draw the closed sliced diagram `d`. Then there is
one starting point on each component of `w`, numbered as the circles of `d`, such that for all
starting points on the circles, taken in any order, the value of `d` under an ad-invariant
functional on a ribbon Hopf algebra is the value of the corresponding form on the coinvariants, in
every factor, on the universal invariant of the word. -/
theorem adInvariantEvaluation_eq_of_draws {κ : Type*} (d : Canon.SlicedTangle κ (NoCoupon κ) [] [])
    (h : Draws w (d.colourStrands fun _ => ())) :
    ∃ g : Fin d.numComponents → ℕ × Bool × ℕ, IsStart w g ∧
      ∀ {n : ℕ} (ord : Fin n ≃ Fin d.numComponents) (g' : Fin n → ℕ × Bool × ℕ),
        (∀ i, g' i ∈ orbit w (g (ord i))) → ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H]
          [HopfAlgebra k H] {R : H ⊗[k] H} {v : H} (hv : Canon.IsRibbonElement R v) {χ : H →ₗ[k] k}
          (hχ : Canon.IsAdInvariant χ),
          Canon.adInvariantEvaluation hv χ hχ d =
            Hopf.piTensorForm k (fun _ => hχ.onCoinvariants)
              (universalLinkInvariant k R v w g') := by
  obtain ⟨g, hg, hf⟩ := exists_componentProducts_eq.{u₁, u₂} d h
  refine ⟨g, hg, fun {n} ord g' hg' {k H} _ _ _ {R v} hv {χ} hχ => ?_⟩
  refine Eq.trans ?_ ((congrArg (Hopf.piTensorForm k fun _ => hχ.onCoinvariants)
    (universalLinkInvariant_eq_reindex hv h.1 hg ord hg')).trans
      (piTensorForm_reindex hχ.onCoinvariants ord _)).symm
  refine Eq.trans ?_ (congrArg (Hopf.piTensorForm k fun _ => hχ.onCoinvariants)
    (componentTensor_eq hv h.1 hg (hf hv)))
  refine LinearMap.congr_fun (congrArg PiTensorProduct.lift ?_) (Canon.componentTensor hv d)
  ext y
  simp

/-- Every linear form on the coinvariants comes from an ad-invariant functional. -/
theorem exists_onCoinvariants_eq {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (f : (H ⧸ adjointRelations k H) →ₗ[k] k) :
    ∃ (χ : H →ₗ[k] k) (hχ : Canon.IsAdInvariant χ), hχ.onCoinvariants = f := by
  refine ⟨f ∘ₗ universalQuantumTrace k H, fun h x => ?_, Submodule.linearMap_qext _ rfl⟩
  have : universalQuantumTrace k H (Canon.adjointValue (k := k) h x) =
      universalQuantumTrace k H (Coalgebra.counit (R := k) h • x) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(h, x), rfl⟩)
  rw [LinearMap.comp_apply, this, map_smul, map_smul]
  rfl

end Evaluation

end Published3.Links.UniversalLinkInvariant

end

/-
The Fuss–Catalan planar algebra, presented on its own elements.
-/
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourTrace
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleOperations

/-!
# The Fuss–Catalan algebras as a presented planar algebra

Doubling of strings makes the Fuss–Catalan algebras a planar algebra labelled by its own
elements: the presenting maps extend the values of tangles linearly.  An annular tangle acts
linearly, because a tangle put among straight strings has the value of the box labelled by its
value.

## Main results

* `TemperleyLiebB.FussCatalan.wordValue_shift_eq_box`: a tangle among straight strings.
* `TemperleyLiebB.FussCatalan.exists_presentation_tangleMap`: the presentation.
-/

namespace TemperleyLiebB.FussCatalan

open PlanarAlgebraB PlanarAlgebraB.WordCalc ColourModel

universe u

variable {k : ℕ} [NeZero k] {K : Type u} [CommRing K] (a : Fin k → K) {n : ℕ}

/-- A tangle moved to the strings `p`, …, `p + n - 1` of `c` straight strings has the value of the
box at that place labelled by the value of the tangle. -/
theorem wordValue_shift_eq_box {p c : ℕ} (hp : p + n ≤ c) (hs : shade false p = false)
    (w : List (Slice fun j => FussCatalan K a j)) (h : Valid false n w n)
    (h' : Valid false c (w.map (Slice.shift p)) c)
    (hb : Valid (L := fun j => FussCatalan K a j) false c
      [Slice.box p (tangleValue a w h)] c) :
    wordValue a (w.map (Slice.shift p)) c c h' = wordValue a _ c c hb := by
  classical
  obtain ⟨F, hF⟩ := exists_linearMap_wordValue_box a (u := []) (v := []) (c := c) (b := c)
    (j := n) (p := p) rfl rfl hp hs
  refine Eq.trans ?_ (hF (tangleValue a w h) hb).symm
  refine (wordValue_shift_induction a p F (fun v h h' => ?_) w h h').symm
  obtain ⟨D, e, hD, hm⟩ := exists_wordValue_eq a v n n ((valid_basisSlice a).1 h) h
  obtain ⟨D', e', hD', hm'⟩ := exists_wordValue_eq a (v.map (Slice.shift p)) c c
    ((valid_basisSlice a).1 h') h'
  have hbv : Valid false c [Slice.box (L := fun j => AdmissibleDiagram k j) p D] c :=
    ⟨⟨hp, hs⟩, by show c - n + n = c; omega⟩
  obtain ⟨D₀, e₀, hD₀, hm₀⟩ := exists_wordValue_eq a [Slice.box p D] c c hbv
    ((valid_basisSlice a).2 hbv)
  rw [hD, hD']
  have hs' : ((Finsupp.single D (∏ i, a i ^ e i) : _ →₀ K) : FussCatalan K a n) =
      (∏ i, a i ^ e i) • basis K a n D :=
    ((Finsupp.smul_single _ _ _).trans (congrArg _ (by rw [smul_eq_mul, mul_one]))).symm
  show F ((Finsupp.single D (∏ i, a i ^ e i) : _ →₀ K) : FussCatalan K a n) = _
  rw [hs', map_smul, show F (basis K a n D) = Finsupp.single D₀ (∏ i, a i ^ e₀ i) from
    (hF _ ((valid_basisSlice a).2 hbv)).symm.trans hD₀, Finsupp.smul_single, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  obtain ⟨rfl, he⟩ := eq_of_forall_mat (D := D₀) (D' := D') (e := fun i => e i + e₀ i)
    (e' := e') fun i => by
      have hwf := PlanarAlgebraB.Tensor.wf_of_valid ((valid_basisSlice a).1 h)
      have hsh : toMat c c (wordOp (boxMat i) (v.map (Slice.shift p))) =
          toMat c c (locAt p n (wordOp (boxMat i) v)) := toMat_congr fun x hx => by
        rw [show (Slice.shift p : Slice (fun j => AdmissibleDiagram k j) → _) =
          fun g => (p + g.1, g.2) from funext fun g => rfl]
        exact wordOp_map_shift_eq_locAt (boxMat i) hwf p hp hx
      rw [← hm' i, hsh, ← locAt_matOp_toMat_wordOp (boxMat i) hwf p, hm i, matOp_smul,
        locAt_smul, toMat_smul, pow_add, mul_smul, ← hm₀ i]
      rfl
  rw [← he]
  simp only [pow_add]

/-- The inclusion by a block of vertical strands is injective. -/
theorem incl_injective : Function.Injective (incl a n) := by
  classical
  choose D' h1 h2 using fun D => incl_basis (K := K) (a := a) (n := n) D
  have hinj : Function.Injective D' := fun D E hDE => by
    refine (eq_of_forall_mat (e := fun _ => 0) (e' := fun _ => 0) fun i => ?_).1
    ext α β
    have hD := h2 D i (Fin.snoc α false) (Fin.snoc β false)
    have hE := h2 E i (Fin.snoc α false) (Fin.snoc β false)
    rw [hDE] at hD
    simp [Function.comp_def] at hD hE
    simp [← hD, ← hE]
  have hli := (basis K a (n + 1)).linearIndependent.comp D' hinj
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
  rw [← (basis K a n).linearCombination_repr x, Finsupp.apply_linearCombination,
    show (incl a n) ∘ basis K a n = basis K a (n + 1) ∘ D' from funext h1] at hx
  rw [← (basis K a n).linearCombination_repr x, linearIndependent_iff.1 hli _ hx, map_zero]

/-- **The Fuss–Catalan planar algebra.** Its own elements present the Fuss–Catalan algebras, a
tangle being sent to its value under doubling. -/
theorem exists_presentation_tangleMap :
    ∃ (ι : ∀ j, FussCatalan K a j →ₐ[K] FussCatalan K a (j + 1))
      (Φ : Presentation K (fun j => FussCatalan K a j) (fun j => FussCatalan K a j) ι),
      ∀ (j : ℕ) (T : TangleB (fun j => FussCatalan K a j) false j j),
        Φ.toFun j (MonoidAlgebra.of K _ T) = tangleMap a T := by
  let val : ∀ j, TangleB (fun j => FussCatalan K a j) false j j →* FussCatalan K a j := fun _ =>
    { toFun := tangleMap a, map_one' := tangleMap_one a, map_mul' := tangleMap_mul a }
  refine ⟨fun j => AlgHom.ofLinearMap (incl a j) incl_one incl_mul,
    Presentation.exists_of_monoidHom val (fun j x => ?_) (fun j => incl_injective a)
      (fun j T => tangleMap_addStrand a T) fun i j A => ?_⟩
  · exact ⟨MonoidAlgebra.of K _ (TangleB.box x),
      (MonoidAlgebra.lift_of _ _).trans (tangleMap_box a x)⟩
  obtain ⟨u, v, p, c, hu, hp, hs, hv, hA⟩ := A.exists_act_eq_context
  obtain ⟨F, hF⟩ := exists_linearMap_wordValue_box a hu hv hp hs
  refine ⟨F, fun T => ?_⟩
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  obtain ⟨h', hA'⟩ := hA t ht
  show tangleMap a (A.act (TangleB.ofWord t ht)) = F (tangleValue a t ht)
  rw [hA']
  have hsh := valid_map_shift hs hp ht
  have hbox : Valid (L := fun j => FussCatalan K a j) false c
      [Slice.box p (tangleValue a t ht)] c := ⟨⟨hp, hs⟩, by show c - i + i = c; omega⟩
  refine Eq.trans ?_ (hF _ (hu.append (hbox.append hv)))
  show wordValue a (u ++ t.map (Slice.shift p) ++ v) j j h' =
    wordValue a (u ++ ([Slice.box p (tangleValue a t ht)] ++ v)) j j _
  rw [wordValue_append a (u ++ t.map (Slice.shift p)) v (hu.append hsh) hv h',
    wordValue_append a u (t.map (Slice.shift p)) hu hsh,
    wordValue_append a u _ hu (hbox.append hv), wordValue_append a _ v hbox hv,
    wordValue_shift_eq_box a hp hs t ht hsh hbox, colouredCompose_assoc]

end TemperleyLiebB.FussCatalan

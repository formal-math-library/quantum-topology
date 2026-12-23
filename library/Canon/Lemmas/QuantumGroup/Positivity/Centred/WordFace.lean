/-
The decompositions of the rings of the words over the face of the current chains.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Dimension
import Canon.Lemmas.QuantumGroup.Positivity.Induction.Members
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Descent
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.CentredDecomposition
import Canon.Lemmas.QuantumGroup.Positivity.Centred.WordModule

/-!
# Centred decompositions of the rings of the words

The classes of the nodes of the current chains and the nef class of the line layer span a face
of the nef classes in the ring of the configuration of a word; the sum of these generators lies
in the interior of the face, and the subalgebra of the face holds the polynomials in `h` and the
current coordinates.  So the mixed Hodge–Riemann property gives centred decompositions over it.

## Main definitions and results

* `QuantumGroup.PositivityRoute.sideLift`, `QuantumGroup.PositivityRoute.sideClass`
* `QuantumGroup.PositivityRoute.wordSpan`,
  `QuantumGroup.PositivityRoute.exists_isRelInterior_sideClass`
* `QuantumGroup.PositivityRoute.nonempty_centredDecomposition`
* `QuantumGroup.PositivityRoute.exists_dimension_eq`
-/

open Finset MvPolynomial HodgeRiemann

noncomputable section

namespace QuantumGroup.PositivityRoute

section Nef

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : LefschetzAlgebra A} {K : Set A}

theorem isNef_add {a b : A} (ha : IsNef L K a) (hb : IsNef L K b) : IsNef L K (a + b) :=
  ⟨add_mem ha.1 hb.1, fun t ht l hl => by
    rw [smul_add, add_assoc]; exact ha.2 t ht _ (hb.2 t ht l hl)⟩

theorem isNef_smul {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : IsNef L K a) : IsNef L K (r • a) :=
  ⟨Submodule.smul_mem _ r ha.1, fun t ht l hl => by
    rw [smul_smul]; exact ha.2 _ (mul_nonneg ht hr) l hl⟩

theorem isNef_zero : IsNef L K 0 := ⟨zero_mem _, fun t _ l hl => by simpa using hl⟩

/-- The classes of the face of a nef class are closed under linear combinations. -/
theorem isFaceClass_of_mem_span {c : A} (hc : IsNef L K c) {S : Set A}
    (hS : ∀ f ∈ S, IsFaceClass L K c f) {f : A} (hf : f ∈ Submodule.span ℝ S) :
    IsFaceClass L K c f := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hS f hf
  | zero => exact ⟨zero_mem _, 1, one_pos, fun s _ => by simpa using hc⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha1, εa, hεa, ha⟩ := ha
    obtain ⟨hb1, εb, hεb, hb⟩ := hb
    refine ⟨add_mem ha1 hb1, min εa εb / 2, by positivity, fun s hs => ?_⟩
    have h2 : |2 * s| < min εa εb := by rw [abs_mul, abs_two]; linarith
    have := isNef_smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (isNef_add (ha _ (h2.trans_le (min_le_left _ _))) (hb _ (h2.trans_le (min_le_right _ _))))
    convert this using 1
    module
  | smul r a _ ha =>
    obtain ⟨ha1, ε, hε, ha⟩ := ha
    refine ⟨Submodule.smul_mem _ r ha1, ε / (|r| + 1), by positivity, fun s hs => ?_⟩
    rw [smul_smul]
    refine ha _ ?_
    rw [lt_div_iff₀ (by positivity)] at hs
    rw [abs_mul]
    nlinarith [abs_nonneg s]

end Nef

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {N : ℕ}

variable (ν) in
/-- A polynomial in the line layer, at the coordinates of the current chain. -/
def sideLift : Polynomial (Pol ν) →ₐ[ℝ] Polynomial (MvPolynomial (Var ν ⊕ Var ν) ℝ) :=
  Polynomial.mapAlgHom (rename Sum.inr)

omit [Fintype I] [LinearOrder I] in
theorem sideLift_C (a : Pol ν) :
    sideLift ν (Polynomial.C a) = Polynomial.C (rename Sum.inr a) := by
  simp [sideLift]

/-- The classes of the polynomials in `h` and the current coordinates. -/
def sideClass (N : ℕ) (w : Word ν) : Polynomial (Pol ν) →ₐ[ℝ] WordRing C w N :=
  (wordClass C w N).comp (sideLift ν)

/-- The classes of the levels of a chain are polynomials in its coordinates. -/
theorem exists_aeval_eq_nodeClass (side : Var ν → Var ν ⊕ Var ν)
    (ch : ∀ i, Fin (ν i + 1) → Option (Fin (Stage.tower ν N).numNodes))
    (hlast : ∀ i, ch i (Fin.last _) = none)
    (hstep : ∀ v : Var ν, coordClass ν N (side v) =
      (Stage.tower ν N).config.nodeClass (ch v.1 v.2.castSucc) -
        (Stage.tower ν N).config.nodeClass (ch v.1 v.2.succ))
    (i : I) (r : Fin (ν i + 1)) :
    ∃ p : Pol ν, aeval (coordClass ν N) (rename side p) =
      (Stage.tower ν N).config.nodeClass (ch i r) := by
  induction r using Fin.reverseInduction with
  | last => exact ⟨0, by rw [hlast, map_zero, map_zero]; rfl⟩
  | cast r ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p + X ⟨i, r⟩, by rw [map_add, map_add, hp, rename_X, aeval_X, hstep ⟨i, r⟩]; ring⟩

omit [LinearOrder I] in
theorem sum_castSucc_sub_succ {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n + 1) → A) :
    ∑ s : Fin n, (f s.castSucc - f s.succ) = f 0 - f (Fin.last n) := by
  rw [sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← Fin.sum_univ_castSucc, Fin.sum_univ_succ]

/-- The sum of the current coordinates of a vertex has the class of level `0` of either chain. -/
theorem sideClass_sum_X (hN : 0 < N) (w : Word ν) (i : I) :
    sideClass C N w (Polynomial.C (∑ s, X ⟨i, s⟩)) = Ideal.Quotient.mk _
        ((Stage.tower ν N).config.nodeClass ((Stage.tower ν N).first i 0)) ∧
      sideClass C N w (Polynomial.C (∑ s, X ⟨i, s⟩)) = Ideal.Quotient.mk _
        ((Stage.tower ν N).config.nodeClass ((Stage.tower ν N).chain i 0)) := by
  have hs : ∑ s, (X (⟨i, s⟩ : Var ν) : Pol ν) ∈ symmetricPart ν := fun σ => by
    simp only [map_sum, rename_X]
    exact Equiv.sum_comp (σ i) fun s => (X (⟨i, s⟩ : Var ν) : Pol ν)
  constructor
  · rw [sideClass, AlgHom.comp_apply, sideLift_C, wordClass_symmetric C w hN hs, wordClass,
      AlgHom.comp_apply, wordMap_C, map_sum, map_sum, Ideal.Quotient.mkₐ_eq_mk]
    simp only [rename_X, aeval_X, coordClass, Sum.elim_inl]
    rw [sum_castSucc_sub_succ fun s =>
      (Stage.tower ν N).config.nodeClass ((Stage.tower ν N).first i s),
      Stage.isGood_tower.first_last]
    simp [Configuration.nodeClass]
  · rw [sideClass, AlgHom.comp_apply, sideLift_C, wordClass,
      AlgHom.comp_apply, wordMap_C, map_sum, map_sum, Ideal.Quotient.mkₐ_eq_mk]
    simp only [rename_X, aeval_X, coordClass, Sum.elim_inr]
    rw [sum_castSucc_sub_succ fun s =>
      (Stage.tower ν N).config.nodeClass ((Stage.tower ν N).chain i s),
      Stage.isGood_tower.chain_last]
    simp [Configuration.nodeClass]

/-- The span of the classes of `h` and of the current coordinates. -/
def wordSpan (N : ℕ) (w : Word ν) : Submodule ℝ (WordRing C w N) :=
  Submodule.span ℝ (insert (sideClass C N w Polynomial.X)
    (Set.range fun v : Var ν => sideClass C N w (Polynomial.C (X v))))

/-- The subalgebra of the span holds the classes of the polynomials in `h` and the current
coordinates. -/
theorem sideClass_mem_adjoin_wordSpan (w : Word ν) (q : Polynomial (Pol ν)) :
    sideClass C N w q ∈ Algebra.adjoin ℝ (wordSpan C N w : Set (WordRing C w N)) := by
  set B := Algebra.adjoin ℝ (wordSpan C N w : Set (WordRing C w N))
  have hCB : ∀ p : Pol ν, sideClass C N w (Polynomial.C p) ∈ B := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [show (Polynomial.C (MvPolynomial.C r) : Polynomial (Pol ν)) = algebraMap ℝ _ r from rfl,
        AlgHom.commutes]
      exact B.algebraMap_mem r
    | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
    | mul_X f v hf =>
      rw [map_mul, map_mul]
      exact mul_mem hf (Algebra.subset_adjoin (Submodule.subset_span (Or.inr ⟨v, rfl⟩)))
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hX : sideClass C N w Polynomial.X ∈ B :=
      Algebra.subset_adjoin (Submodule.subset_span (Or.inl rfl))
    exact mul_mem (hCB a) (pow_mem hX k)

/-- One polynomial in `h` and the current coordinates has, for every word, a class interior to
the nef classes of the span. -/
theorem exists_isRelInterior_sideClass (hN : 0 < N) :
    ∃ q₀ : Polynomial (Pol ν), ∀ w : Word ν, IsRelInterior (wordLefschetz C w N)
      ((Stage.tower ν N).config.ampleCone (wordArrows C w N)) (wordSpan C N w)
      (sideClass C N w q₀) := by
  classical
  let T := Stage.tower ν N
  have hT := Stage.isGood_tower (ν := ν) (N := N)
  let node : (Σ i, Fin (ν i + 1)) → MvPolynomial T.config.Gen ℝ := fun x =>
    T.config.nodeClass (T.chain x.1 x.2)
  choose pu hpu using fun x : Σ i, Fin (ν i + 1) => exists_aeval_eq_nodeClass (Sum.inr)
    T.chain hT.chain_last (fun _ => rfl) x.1 x.2
  let pf : Fin (Fintype.card (QuiverArrow C)) → Pol ν := fun a =>
    ∑ s, X ⟨((arrowIndex C).symm a).1.2, s⟩
  have hpf : ∀ a w, sideClass C N w (Polynomial.C (pf a)) = _ := fun a w =>
    (sideClass_sum_X C hN w _).1
  let hgen : T.config.Gen := Sum.inr (Sum.inr ())
  let coneH : ∀ w : Word ν, WordRing C w N := fun w =>
    Ideal.Quotient.mk _ (T.config.coneGen (wordArrows C w N) hgen)
  let c : ∀ w : Word ν, WordRing C w N := fun w =>
    coneH w + ∑ x, Ideal.Quotient.mk _ (node x)
  let q₀ : Polynomial (Pol ν) :=
    Polynomial.X + Polynomial.C (∑ a, pf a) + Polynomial.C (∑ x, pu x)
  have hC : ∀ (w : Word ν) (p : Pol ν), sideClass C N w (Polynomial.C p) =
      Ideal.Quotient.mk _ (aeval (coordClass ν N) (rename Sum.inr p)) := fun w p => by
    rw [sideClass, AlgHom.comp_apply, sideLift_C, wordClass, AlgHom.comp_apply, wordMap_C,
      Ideal.Quotient.mkₐ_eq_mk]
  have hX : ∀ w : Word ν, sideClass C N w Polynomial.X = Ideal.Quotient.mk _ (X hgen) := fun w => by
    rw [sideClass, AlgHom.comp_apply, sideLift, Polynomial.coe_mapAlgHom, Polynomial.map_X,
      wordClass, AlgHom.comp_apply, wordMap_X]
    rfl
  have hq₀ : ∀ w, sideClass C N w q₀ = c w := fun w => by
    simp only [q₀, c, coneH, hgen, Configuration.coneGen, map_add, map_sum, hpf, hX, hC, hpu]
    rfl
  have hnodeW : ∀ (w : Word ν) x, Ideal.Quotient.mk _ (node x) ∈ wordSpan C N w := by
    rintro w ⟨i, r⟩
    induction r using Fin.reverseInduction with
    | last => simp [node, T, hT.chain_last, Configuration.nodeClass]
    | cast r ih =>
      have h := hC w (X ⟨i, r⟩)
      rw [rename_X, aeval_X] at h
      simp only [coordClass, Sum.elim_inr, map_sub] at h
      rw [eq_sub_iff_add_eq] at h
      have hm := add_mem (Submodule.subset_span (Or.inr ⟨_, rfl⟩) :
        sideClass C N w (Polynomial.C (X ⟨i, r⟩)) ∈ wordSpan C N w) ih
      exact (h ▸ hm :)
  have hsumW : ∀ (w : Word ν) a, sideClass C N w (Polynomial.C (pf a)) ∈ wordSpan C N w :=
    fun w a => by
    simp only [pf, map_sum]
    exact sum_mem fun s _ => Submodule.subset_span (Or.inr ⟨_, rfl⟩)
  have hgen_nef : ∀ (w : Word ν) (y : T.config.Gen), IsNef (wordLefschetz C w N)
      (T.config.ampleCone (wordArrows C w N))
      (Ideal.Quotient.mk _ (T.config.coneGen (wordArrows C w N) y)) := fun w y =>
    Configuration.isNef_of_combination
      (Configuration.mk_mem_gradePiece (Configuration.coneGen_isHomogeneous y))
      (t := fun y' => if y' = y then 1 else 0) (fun y' => by split_ifs <;> norm_num) (by simp [T])
  have hnode_nef : ∀ (w : Word ν) x, IsNef (wordLefschetz C w N)
      (T.config.ampleCone (wordArrows C w N)) (Ideal.Quotient.mk _ (node x)) := fun w x => by
    rcases h : T.chain x.1 x.2 with _ | r
    · simpa [node, h, Configuration.nodeClass] using isNef_zero
    · simpa [node, h, Configuration.nodeClass, Configuration.coneGen] using
        hgen_nef w (Sum.inl r)
  have hsum_nef : ∀ (w : Word ν) (s : Finset (Σ i, Fin (ν i + 1))), IsNef (wordLefschetz C w N)
      (T.config.ampleCone (wordArrows C w N))
      (coneH w + ∑ x ∈ s, Ideal.Quotient.mk _ (node x)) := fun w s => by
    induction s using Finset.induction with
    | empty => simpa using hgen_nef w hgen
    | insert a s ha ih =>
      rw [sum_insert ha, add_left_comm]
      exact isNef_add (hnode_nef w a) ih
  refine ⟨q₀, fun w => ?_⟩
  rw [hq₀]
  have hcnef : IsNef (wordLefschetz C w N) (T.config.ampleCone (wordArrows C w N)) (c w) :=
    hsum_nef w univ
  let S : Set (WordRing C w N) := insert (c w) (Set.range fun x => Ideal.Quotient.mk _ (node x))
  have hface : ∀ f ∈ Submodule.span ℝ S,
      IsFaceClass (wordLefschetz C w N) (T.config.ampleCone (wordArrows C w N)) (c w) f :=
    fun f hf => isFaceClass_of_mem_span hcnef (fun f hf => by
      rcases hf with rfl | ⟨x, rfl⟩
      · refine ⟨hcnef.1, 1, one_pos, fun s hs => ?_⟩
        rw [show c w + s • c w = (1 + s) • c w by rw [add_smul, one_smul]]
        exact isNef_smul (by linarith [(abs_lt.1 hs).1]) hcnef
      · refine ⟨(hnode_nef w x).1, 1, one_pos, fun s hs => ?_⟩
        have := isNef_add (hsum_nef w (univ.erase x))
          (isNef_smul (show (0 : ℝ) ≤ 1 + s by linarith [(abs_lt.1 hs).1]) (hnode_nef w x))
        convert this using 1
        simp only [c]
        rw [← add_sum_erase _ _ (mem_univ x)]
        module) hf
  have hnode : ∀ x, Ideal.Quotient.mk _ (node x) ∈ Submodule.span ℝ S := fun x =>
    Submodule.subset_span (Or.inr ⟨x, rfl⟩)
  have hle : wordSpan C N w ≤ Submodule.span ℝ S := by
    refine Submodule.span_le.2 ?_
    rintro f (rfl | ⟨v, rfl⟩)
    · have h : sideClass C N w Polynomial.X = c w -
          sideClass C N w (Polynomial.C (∑ a, pf a)) -
            sideClass C N w (Polynomial.C (∑ x, pu x)) := by
        rw [← hq₀]
        simp only [q₀, map_add]
        ring
      rw [SetLike.mem_coe, h, map_sum, map_sum, map_sum, map_sum]
      refine sub_mem (sub_mem (Submodule.subset_span (Or.inl rfl)) (sum_mem fun a _ => ?_))
        (sum_mem fun x _ => by rw [hC, hpu]; exact hnode x)
      rw [(sideClass_sum_X C hN w _).2]
      exact hnode ⟨_, 0⟩
    · simp only [SetLike.mem_coe]
      rw [hC, rename_X, aeval_X]
      simp only [coordClass, Sum.elim_inr, map_sub]
      exact sub_mem (hnode ⟨v.1, v.2.castSucc⟩) (hnode ⟨v.1, v.2.succ⟩)
  have hcW : c w ∈ wordSpan C N w := by
    rw [← hq₀]
    simp only [q₀, map_add, map_sum]
    exact add_mem (add_mem (Submodule.subset_span (Or.inl rfl)) (sum_mem fun a _ => hsumW w a))
      (sum_mem fun x _ => by rw [hC, hpu]; exact hnodeW w x)
  exact ⟨fun f hf => (hface f (hle hf)).1, hcW, hcnef, fun f hf => (hface f (hle hf)).2⟩

/-- The mixed Hodge–Riemann property gives centred decompositions over a span with a class
interior to its nef classes. -/
theorem nonempty_centredDecomposition {A : Type} [CommRing A] [Algebra ℝ A]
    {L : LefschetzAlgebra A} {K : Set A} {F : Submodule ℝ A} {c : A} (hK : IsOpenCone L K)
    (hHR : IsMixedHR L K 1 L.dim) (hc : IsRelInterior L K F c) :
    Nonempty (CentredDecomposition L F c) := by
  have hd : IsWeightDatum L 1 c L.dim := ⟨le_rfl, by simpa using L.one_mem, hc.2.2.1.1⟩
  obtain ⟨l, hl⟩ := hK.nonempty
  exact exists_centredDecomposition hK hc.1 hc.2.1 hl (hHR.hasGradedHL hK hd hc.2.2.1)
    (hHR.hasGradedHR hK hd hc.2.2.1)
    fun f hf y n x hx => hHR.hasFaceShift hK hd hc.2.2.1 f ⟨hc.1 hf, hc.2.2.2 f hf⟩ n y x hx

variable (ν) in
/-- The socle degrees of the rings of the words differ from the numbers of entries by one
integer. -/
theorem exists_dimension_eq (N : ℕ) : ∃ d₀ : ℤ, ∀ w : Word ν,
    (Stage.tower ν N).config.dimension (wordArrows C w N) = entryCount C w + d₀ := by
  refine ⟨(Stage.tower ν N).config.dimension (k := 0) Fin.elim0, fun w => ?_⟩
  have h0 : Fintype.card ((Stage.tower ν N).config.Entry
      (Fin.elim0 : Fin 0 → (Stage.tower ν N).config.Arrow)) = 0 := by simp
  simp only [Configuration.dimension, h0, card_entry]
  ring

end QuantumGroup.PositivityRoute

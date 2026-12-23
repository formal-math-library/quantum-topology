import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Central
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Semisimple
import Canon.Lemmas.TensorCat.Centralizer

/-!
# Transparent endomorphisms of the units of the two-vertex model

At the vertex `0` an endomorphism of the unit is transparent exactly when its lines have no flux,
no sign and are fixed by the flip; at the vertex `1` every endomorphism is transparent.  These are
the essential image of the super vector spaces.

## Main results

* `ShortProofs.HigherFusion.TwoVertex.mugerCenter_iff_isPlain`: the transparent endomorphisms.
* `ShortProofs.HigherFusion.TwoVertex.mugerCenter_eq`: they come from super vector spaces.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat groupCohomology

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i : Fin 2}

omit [Field k] in
theorem endState_unit (V : Arrow (unitObj k i) (unitObj k i)) {s : State} (hs : s ∈ states i.val)
    {d : List ℕ} (hd : d ∈ basis V.word s) :
    endState V.word s d = s ∧ shift (flux V.word d) s = s := by
  obtain ⟨h₁, h₂⟩ := V.respects s hs d hd
  have hl : (endState V.word s d).length = i.val :=
    length_endState V.typed (mem_states.1 hs) hd
  rw [List.take_of_length_le hl.le, List.take_of_length_le (mem_states.1 hs).le] at h₁
  refine ⟨h₁, ?_⟩
  simp only [unitObj, Nat.sub_self, List.drop_zero, h₁] at h₂
  exact h₂.symm

omit [Field k] in
theorem flux_eq_zero (hi : i.val ≠ 0) (V : Arrow (unitObj k i) (unitObj k i)) {s : State}
    (hs : s ∈ states i.val) {d : List ℕ} (hd : d ∈ basis V.word s) : flux V.word d = 0 := by
  have hl := mem_states.1 hs
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (show s.length = 1 by omega)
  simpa [shift] using (endState_unit V hs hd).2

theorem unitSign_eq_one_iff (h2 : (2 : k) ≠ 0) {c : ZMod 2} :
    unitSign k c = 1 ↔ c = 0 := by
  rcases eq_zero_or_one c with rfl | rfl
  · simp [unitSign]
  · simp only [unitSign, one_ne_zero, if_false, iff_false]
    intro h
    exact h2 (by linear_combination -h)

/-- The lines of an endomorphism of a unit have no flux and, at the vertex `0`, no sign and are
fixed by the flip. -/
def IsPlain (z : (gray k).EndUnit i) : Prop :=
  ∀ s ∈ states i.val, ∀ d ∈ basis (Arrow.word (k := k) z) s,
    flux (Arrow.word (k := k) z) d = 0 ∧ (i.val = 0 →
      sign (Arrow.word (k := k) z) d = 0 ∧ flip (Arrow.word (k := k) z) d = d)

/-- The entries of the double braiding of two endomorphisms of a unit. -/
theorem toFun_doubleBraiding (z z' : (gray k).EndUnit i) {s : State} (hs : s ∈ states i.val)
    {d c : List ℕ} (q : List ℕ) (hd : d ∈ basis (Arrow.word (k := k) z) s)
    (hc : c ∈ basis (Arrow.word (k := k) z') s) :
    Mat.toFun (k := k) ((β_ z z').hom ≫ (β_ z' z).hom) s (d ++ c) q =
      if flipBy (flux (Arrow.word (k := k) z') c) (Arrow.word (k := k) z) d ++
          flipBy (flux (Arrow.word (k := k) z) d) (Arrow.word (k := k) z') c = q then
        unitSign k (flux (Arrow.word (k := k) z') c * sign (Arrow.word (k := k) z) d +
          flux (Arrow.word (k := k) z) d * sign (Arrow.word (k := k) z') c) else 0 := by
  let Z : Arrow (unitObj k i) (unitObj k i) := z
  let Z' : Arrow (unitObj k i) (unitObj k i) := z'
  obtain ⟨he', hf'⟩ := endState_unit Z' hs hc
  have hd' : flipBy (flux Z'.word c) Z.word d ∈ basis Z.word (endState Z'.word s c) := by
    have h := flipBy_mem (flux Z'.word c) (show d ∈ basis Z.word s from hd)
    rw [hf'] at h; rw [he']; exact h
  have hm : c ++ flipBy (flux Z'.word c) Z.word d ∈ basis (compArrow Z' Z).word s :=
    (append_mem_basis (length_of_mem hc)).2 ⟨hc, hd'⟩
  have hc' : c ∈ basis Z'.word (endState Z.word s d) := by rw [(endState_unit Z hs hd).1]; exact hc
  refine (toFun_comp_single (x := unitObj k i) (y := unitObj k i) (W := compArrow Z' Z) _ q hm
    fun m _ => toFun_braiding z z' hs m hd hc').trans ?_
  rw [toFun_braiding z' z hs q hc hd', flux_flipBy _ hd, parity_flipBy _ hd, mul_ite, mul_zero,
    ← unitSign_add, parity]
  congr 2
  linear_combination (CharTwo.add_self_eq_zero
    (total Core.parity (Arrow.word (k := k) z') c * total Core.parity (Arrow.word (k := k) z) d))

theorem mugerCenter_of_isPlain {z : (gray k).EndUnit i} (hz : IsPlain z) :
    mugerCenter ((gray k).EndUnit i) z := fun z' _ => by
  let Z : Arrow (unitObj k i) (unitObj k i) := z
  let Z' : Arrow (unitObj k i) (unitObj k i) := z'
  refine hom_ext' (x := unitObj k i) (y := unitObj k i) (V := compArrow Z Z')
    (W := compArrow Z Z') fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨d, c, rfl, -, hd, hc'⟩ := exists_split hc.2.1
  rw [(endState_unit Z hs hd).1] at hc'
  obtain ⟨hf, h₀⟩ := hz s hs d hd
  have key : flipBy (flux Z'.word c) Z.word d = d ∧ flux Z'.word c * sign Z.word d = 0 := by
    by_cases hi : i.val = 0
    · obtain ⟨hs₀, hfl⟩ := h₀ hi
      refine ⟨?_, by rw [show sign Z.word d = 0 from hs₀, mul_zero]⟩
      rcases eq_zero_or_one (flux Z'.word c) with h | h <;> rw [h]
      · rfl
      · exact hfl
    · rw [flux_eq_zero hi Z' hs hc', zero_mul]
      exact ⟨rfl, rfl⟩
  refine (toFun_doubleBraiding z z' hs q hd hc').trans ?_
  refine Eq.trans ?_ (toFun_id (compArrow Z Z') s (d ++ c) q).symm
  rw [hf, key.1, key.2, zero_mul, add_zero, unitSign_zero]
  exact if_congr ⟨fun h => ⟨hs, hc.2.1, h⟩, fun h => h.2.2⟩ rfl rfl

/-- One line at the vertex `0` of given flux and sign. -/
def oneLine (f g : ZMod 2) : Lines 0 0 where
  T := PUnit
  start _ := []
  stop _ := []
  flux _ := f
  parity _ := 0
  sign _ := g
  flip t := t
  length_start _ := rfl
  length_stop _ := rfl
  flip_flip _ := rfl
  start_flip _ := rfl
  stop_flip _ := rfl
  flux_flip _ := rfl
  parity_flip _ := rfl
  sign_flip _ := rfl

theorem oneLine_respects (f g : ZMod 2) : (oneLine f g).Respects (0 : Fin 2) (0 : Fin 2) :=
  fun _ => ⟨rfl, rfl⟩

variable (k) in
/-- The word of one line at the vertex `0`. -/
noncomputable def oneArrow (f g : ZMod 2) : Arrow (unitObj k 0) (unitObj k 0) :=
  (oneLine f g).arrow (oneLine_respects f g)

theorem isPlain_of_mugerCenter (h2 : (2 : k) ≠ 0) {z : (gray k).EndUnit i}
    (hz : mugerCenter ((gray k).EndUnit i) z) : IsPlain z := by
  intro s hs d hd
  let Z : Arrow (unitObj k i) (unitObj k i) := z
  by_cases hi : i.val = 0
  swap
  · exact ⟨flux_eq_zero hi Z hs hd, fun h => absurd h hi⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (mem_states.1 hs)
  have key : ∀ f g : ZMod 2, flipBy f Z.word d = d ∧ f * sign Z.word d + flux Z.word d * g = 0 := by
    intro f g
    let T : (gray k).EndUnit 0 := oneArrow k f g
    have hc : [(oneLine f g).code PUnit.unit] ∈ basis (oneArrow k f g).word [] :=
      (oneLine f g).code_mem_basis PUnit.unit
    have hc' : [(oneLine f g).code PUnit.unit] ∈ basis (oneArrow k f g).word
        (endState Z.word [] d) := by rw [(endState_unit Z hs hd).1]; exact hc
    have hmem :
        d ++ [(oneLine f g).code PUnit.unit] ∈ basis (compArrow Z (oneArrow k f g)).word [] :=
      (append_mem_basis (length_of_mem hd)).2 ⟨hd, hc'⟩
    have h := congrArg (fun φ => Mat.toFun (k := k) φ [] (d ++ [(oneLine f g).code PUnit.unit])
      (d ++ [(oneLine f g).code PUnit.unit])) (hz T trivial)
    have hl := toFun_doubleBraiding z T hs (d ++ [(oneLine f g).code PUnit.unit]) hd hc
    have hr := toFun_id (compArrow Z (oneArrow k f g)) [] (d ++ [(oneLine f g).code PUnit.unit])
      (d ++ [(oneLine f g).code PUnit.unit])
    rw [if_pos ⟨mem_states.2 rfl, hmem, rfl⟩] at hr
    have h' := hl.symm.trans (h.trans hr)
    have hf : flux (oneArrow k f g).word [(oneLine f g).code PUnit.unit] = f :=
      (oneLine f g).flux_atom _
    have hg : sign (oneArrow k f g).word [(oneLine f g).code PUnit.unit] = g :=
      (oneLine f g).sign_atom _
    rw [show Arrow.word (k := k) T = (oneArrow k f g).word from rfl, hf, hg] at h'
    split_ifs at h' with he
    · exact ⟨List.append_inj_left he ((length_flipBy f hd).trans (length_of_mem hd).symm),
        (unitSign_eq_one_iff h2).1 h'⟩
    · exact absurd h'.symm one_ne_zero
  have hf : flux Z.word d = 0 := by simpa using (key 0 1).2
  exact ⟨hf, fun _ => ⟨by simpa [hf] using (key 1 0).2, (key 1 0).1⟩⟩

theorem mugerCenter_iff_isPlain (h2 : (2 : k) ≠ 0) {z : (gray k).EndUnit i} :
    mugerCenter ((gray k).EndUnit i) z ↔ IsPlain z :=
  ⟨isPlain_of_mugerCenter h2, mugerCenter_of_isPlain⟩

theorem isPlain_superArrow (X : SV k) : IsPlain ((superFun k i).obj X) := by
  intro s hs p hp
  obtain ⟨a, rfl⟩ := exists_line hs (show p ∈ basis (superArrow i X).word s from hp)
  obtain ⟨-, h₂, -, h₄, h₅⟩ := line_data hs a
  refine ⟨h₂, fun hi => ⟨h₄, ?_⟩⟩
  obtain rfl : s = [] := List.eq_nil_of_length_eq_zero ((mem_states.1 hs).trans hi)
  exact h₅.symm

omit [Field k] in
theorem shift_headD {s : State} (hs : s ∈ states i.val) :
    shift (s.headD 0) (List.replicate i.val 0) = s ∧
      shift (s.headD 0) s = List.replicate i.val 0 := by
  rw [mem_states] at hs
  fin_cases i
  · obtain rfl := List.eq_nil_of_length_eq_zero hs
    exact ⟨rfl, rfl⟩
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hs
    simp [shift, CharTwo.add_self_eq_zero]

variable (z : Arrow (unitObj k i) (unitObj k i))

/-- The graded basis of the lines at the zero state. -/
def zeroBasis : SV k :=
  VecG.Obj.of k _ {d // d ∈ basis z.word (List.replicate i.val 0)}
    fun d => Multiplicative.ofAdd (parity z.word d.1)

/-- The line of the zero state that corresponds to a line. -/
def zeroLine {s : State} (hs : s ∈ states i.val) {d : List ℕ}
    (hd : d ∈ basis z.word s) : (zeroBasis z).ι :=
  ⟨flipBy (s.headD 0) z.word d, by
    have h := flipBy_mem (s.headD 0) hd
    rwa [(shift_headD hs).2] at h⟩

variable {z}

theorem zeroLine_flip (hz : IsPlain (k := k) (i := i) z) {s : State} (hs : s ∈ states i.val)
    {d : List ℕ}
    (hd : d ∈ basis z.word s) (hs' : shift 1 s ∈ states i.val) :
    zeroLine z hs' (flip_mem hd) = zeroLine z hs hd := by
  refine Subtype.ext ?_
  change flipBy ((shift 1 s).headD 0) z.word (flip z.word d) =
    flipBy (s.headD 0) z.word d
  by_cases hi : i.val = 0
  · obtain rfl : s = [] := List.eq_nil_of_length_eq_zero ((mem_states.1 hs).trans hi)
    rw [((hz _ hs d hd).2 hi).2]; rfl
  · have hne : s ≠ [] := fun h => hi ((mem_states.1 hs).symm.trans (by rw [h]; rfl))
    rw [headD_shift hne]
    rcases eq_zero_or_one (s.headD 0) with h | h <;> rw [h]
    · exact flip_flip hd
    · rfl

open Classical in
/-- The lines of a plain endomorphism of a unit are those of a graded basis. -/
noncomputable def plainEquiv (hz : IsPlain (k := k) (i := i) z) :
    BasisEquiv z (superArrow i (zeroBasis z)) where
  toFun s d :=
    if h : s ∈ states i.val ∧ d ∈ basis z.word s then
      line i (zeroBasis z) s (zeroLine z h.1 h.2) else []
  invFun s p :=
    if h : ∃ a, line i (zeroBasis z) s a = p then
      flipBy (s.headD 0) z.word h.choose.1 else []
  twist s d := s.headD 0 * sign z.word d
  compatible s hs d hd := by
    rw [dif_pos ⟨hs, hd⟩]
    obtain ⟨h₁, h₂, h₃, -, -⟩ := line_data (X := zeroBasis z) hs (zeroLine z hs hd)
    refine ⟨hs, hd, line_mem hs _, (endState_unit _ hs hd).1.trans h₁.symm,
      (hz s hs d hd).1.trans h₂.symm, Eq.trans ?_ h₃.symm⟩
    exact (parity_flipBy _ hd).symm
  invFun_mem s hs p hp := by
    rw [dif_pos (exists_line hs hp)]
    have h := flipBy_mem (s.headD 0) (exists_line hs hp).choose.2
    rwa [(shift_headD hs).1] at h
  left_inv s hs d hd := by
    have he : ∃ a, line i (zeroBasis z) s a = line i (zeroBasis z) s (zeroLine z hs hd) :=
      ⟨_, rfl⟩
    rw [dif_pos (show s ∈ states i.val ∧ d ∈ basis z.word s from ⟨hs, hd⟩), dif_pos he,
      line_injective _ hs he.choose_spec]
    exact (flipBy_flipBy _ _ hd).trans (by rw [CharTwo.add_self_eq_zero]; rfl)
  right_inv s hs p hp := by
    have he := exists_line hs hp
    have hmem : flipBy (s.headD 0) z.word he.choose.1 ∈
        basis z.word s := by
      have h := flipBy_mem (s.headD 0) he.choose.2
      rwa [(shift_headD hs).1] at h
    rw [dif_pos he, dif_pos ⟨hs, hmem⟩]
    refine Eq.trans (congrArg (line i (zeroBasis z) s) (Subtype.ext ?_)) he.choose_spec
    exact (flipBy_flipBy _ _ he.choose.2).trans (by rw [CharTwo.add_self_eq_zero]; rfl)
  map_flip s hs d hd := by
    have hs' : shift 1 s ∈ states i.val :=
      mem_states.2 (by rw [length_shift]; exact mem_states.1 hs)
    rw [dif_pos (show s ∈ states i.val ∧ d ∈ basis z.word s from ⟨hs, hd⟩),
      dif_pos (show shift 1 s ∈ states i.val ∧ flip z.word d ∈ basis z.word (shift 1 s) from
        ⟨hs', flip_mem hd⟩), zeroLine_flip hz hs hd hs']
    exact (line_data hs _).2.2.2.2
  twist_flip s hs d hd := by
    rw [dif_pos ⟨hs, hd⟩, (line_data hs _).2.2.2.1, add_zero, sign_flip hd]
    by_cases hi : i.val = 0
    · have h := ((hz s hs d hd).2 hi).1
      simp [show sign z.word d = 0 from h]
    · have hne : s ≠ [] := fun h => hi ((mem_states.1 hs).symm.trans (by rw [h]; rfl))
      rw [headD_shift hne]; ring

theorem exists_iso_superFun (hz : IsPlain (k := k) (i := i) z) :
    (superFun k i).essImage z :=
  ⟨zeroBasis z, ⟨((plainEquiv hz).iso (k := k)).symm⟩⟩

theorem mugerCenter_eq (h2 : (2 : k) ≠ 0) (i : Fin 2) :
    (superFun k i).essImage = mugerCenter ((gray k).EndUnit i) := by
  ext z
  refine ⟨fun ⟨X, ⟨e⟩⟩ => ?_, fun hz => exists_iso_superFun (isPlain_of_mugerCenter h2 hz)⟩
  exact fun z' _ =>
    Centralize.of_iso_left e (mugerCenter_of_isPlain (isPlain_superArrow X) z' trivial)

end ShortProofs.HigherFusion.TwoVertex

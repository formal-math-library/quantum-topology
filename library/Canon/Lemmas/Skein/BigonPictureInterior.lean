/-
Pictures of the relations of the stated skein module of the bigon in a box: from a picture to
insertions of words in one slab.
-/
import Canon.Lemmas.Skein.BigonPictureCarry
import Canon.Lemmas.Skein.BigonPictureParallelCut
import Canon.Lemmas.Skein.BigonPicturePosition
import Canon.Lemmas.Skein.BigonPictureReadLoop
import Canon.Lemmas.Skein.BigonPictureReadSkein

/-!
# From a picture in the box to insertions in one slab

Framed tangles of the box which are the picture of a relation in the column of a picture chart
are fixed-end isotopic to middle insertions of the words of the relation over one pair of framed
tangles:

* `Skein.Bigon.exists_isMidInsertion_of_isSkeinPicture`: the crossing and its two smoothings
  give a crossing, the empty word and a cap below a cup;
* `Skein.Bigon.exists_isMidInsertion_of_ring`: a free column and the same with a small circle
  give the empty word and a cup below a cap.

The picture is first moved to a clean position (`Skein.Bigon.exists_clean_position`), which
fixes the scale of the smoothings and of the circle; then the slab round the picture is read
(`Skein.Bigon.exists_isCleanSlab_skein`, `Skein.Bigon.exists_isCleanSlab_loop`) and cut out
(`Skein.Bigon.exists_isMidInsertion_of_isCleanSlab`).
-/

open Set

noncomputable section

namespace Skein.Bigon

variable {a c : ℕ} {f g : ℝ → ℝ} {Z₀ κ : ℝ}

/-- **The skein triple in the box.**  Let `Bp` be a framed tangle with a regular column in a
picture chart, with room above the chart.  Then there is a scale `u` such that, for all framed
tangles `BA`, `BB` which with `Bp` are the picture of a skein triple at the scale `u`, the three
are fixed-end isotopic to middle insertions, over one pair `U`, `L`, of a crossing, of the empty
word and of a cap below a cup, on the strands `k`, `k + 1`. -/
theorem exists_isMidInsertion_of_isSkeinPicture {Bp : FramedTangleB a c} {m : ℝ → ℝ}
    (hm : IsRoundAbs m) (hc : IsPictureChart Bp.width Bp.height f g Z₀ κ)
    (hroom : Z₀ + 7 / 2 * κ < Bp.height) (hreg : IsRegularColumn f Z₀ κ Bp) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∀ (aA cA aB cB : ℕ) (BA : FramedTangleB aA cA)
      (BB : FramedTangleB aB cB), IsSkeinPicture f g Z₀ κ m u Bp BA BB →
      ∃ (aU cU aL cL : ℕ) (U : FramedTangleB aU cU) (L : FramedTangleB aL cL) (k : ℕ)
        (Bp' : FramedTangleB a c) (BA' : FramedTangleB aA cA) (BB' : FramedTangleB aB cB),
        Bp.FixedEndIsotopic Bp' ∧ BA.FixedEndIsotopic BA' ∧ BB.FixedEndIsotopic BB' ∧
        k + 2 ≤ L.topWord.length ∧ IsMidInsertion false U L [⟨k, .cross⟩] Bp' ∧
        IsMidInsertion false U L [] BA' ∧
        IsMidInsertion false U L [⟨k, .returnLeft⟩, ⟨k, .returnRight⟩] BB' := by
  obtain ⟨J, Z₁, r, Bp₁, hr0, hr1, hc', hJ, hJ', hcarry, hBp₁, ho⟩ :=
    exists_clean_position hc hroom hreg
  have hu0 : (0 : ℝ) < r / 4 := by positivity
  have h2u : 2 * (r / 4) ≤ 1 / 8 := by linarith
  have h18 : (1 / 8 : ℝ) ≤ 5 / 2 := by norm_num
  refine ⟨r / 4, ⟨hu0, by linarith⟩, fun aA cA aB cB BA BB hpic => ?_⟩
  obtain ⟨hpp, ⟨dA, hpA⟩, ⟨dB, hpB⟩, eA, eB⟩ := hpic
  obtain ⟨BA₁, hBA₁⟩ := hcarry aA cA BA (eA.mono (pictureColumn_subset h2u))
  obtain ⟨BB₁, hBB₁⟩ := hcarry aB cB BB (eB.mono (pictureColumn_subset h2u))
  obtain ⟨Tp', TA', TB', p, q, p', q', Wp, WA, WB, k, l, ip, iA, iB, hpp', hpq', hqq', sp, sA, sB,
      e₁, e₂, hl, hk, wp, wA, wB⟩ :=
    exists_isCleanSlab_skein (Tp := Bp₁) (TA := BA₁) (TB := BB₁) (r := r) (u := r / 4)
      (by rw [hBp₁.width_eq, hBp₁.height_eq]; exact hc') hm hu0 (by linarith) hr1 ho
      (hpp.of_isMoveOf h18 hJ hJ' hBp₁) (hpA.of_isMoveOf h18 hJ hJ' hBA₁)
      (hpB.of_isMoveOf h18 hJ hJ' hBB₁) (eA.of_isMoveOf h2u hJ hBp₁ hBA₁)
      (eB.of_isMoveOf h2u hJ hBp₁ hBB₁)
  obtain ⟨aU, cU, aL, cL, U, L, T₀, T₁, T₂, i₀, i₁, i₂, hL, m₀, m₁, m₂⟩ :=
    exists_isMidInsertion_of_isCleanSlab false sp sA sB hpp' hpq' hqq' e₁ e₂ hl
  rw [wp] at m₀
  rw [wA] at m₁
  rw [wB] at m₂
  exact ⟨aU, cU, aL, cL, U, L, k, T₀, T₁, T₂, (hBp₁.1.trans ip).trans i₀,
    (hBA₁.1.trans iA).trans i₁, (hBB₁.1.trans iB).trans i₂, by omega, m₀, m₁, m₂⟩

/-- **The trivial loop in the box.**  Let the column over the square of half side `5/2` of a
picture chart be free of the framed tangle `B`, with room above the chart.  Then there is a
scale `u` such that, for every framed tangle `B'` which is `B` with a circle of radius `u` in
the column, `B` and `B'` are fixed-end isotopic to middle insertions, over one pair `U`, `L`,
of the empty word and of a cup below a cap at a place `k`. -/
theorem exists_isMidInsertion_of_ring {B : FramedTangleB a c}
    (hc : IsPictureChart B.width B.height f g Z₀ κ) (hroom : Z₀ + 7 / 2 * κ < B.height)
    (hfree : ∀ x ∈ B.framing, x.1 ∉ pictureColumn f Z₀ κ (5 / 2)) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∀ (a' c' : ℕ) (B' : FramedTangleB a' c'),
      IsPictureOn f g Z₀ κ (5 / 2) (ringCore u) B' → EqOff B B' (pictureColumn f Z₀ κ (2 * u)) →
      ∃ (aU cU aL cL : ℕ) (U : FramedTangleB aU cU) (L : FramedTangleB aL cL) (k : ℕ)
        (B₀ : FramedTangleB a c) (B₀' : FramedTangleB a' c'),
        B.FixedEndIsotopic B₀ ∧ B'.FixedEndIsotopic B₀' ∧ k ≤ L.topWord.length ∧
        IsMidInsertion false U L [] B₀ ∧
        IsMidInsertion false U L [⟨k, .returnRight⟩, ⟨k, .returnLeft⟩] B₀' := by
  obtain ⟨J, Z₁, r, B₁, hr0, hr1, hc', hJ, hJ', hcarry, hB₁, ho⟩ :=
    exists_clean_position hc hroom (isRegularColumn_of_forall_notMem hfree)
  have hu0 : (0 : ℝ) < r / 4 := by positivity
  have h2u : 2 * (r / 4) ≤ 1 / 8 := by linarith
  have h18 : (1 / 8 : ℝ) ≤ 5 / 2 := by norm_num
  refine ⟨r / 4, ⟨hu0, by linarith⟩, fun a' c' B' hring e => ?_⟩
  obtain ⟨B₁', hB₁'⟩ := hcarry a' c' B' (e.mono (pictureColumn_subset h2u))
  have hfree' : ∀ x ∈ B₁.framing, x.1 ∉ pictureColumn f Z₁ κ (1 / 8) := by
    intro x hx
    rw [hB₁.2] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hJ' y fun hyc => hfree y hy (pictureColumn_subset h18 hyc)
  obtain ⟨T₁, T₁', p, q, p', q', W, W', k, l, i, i', hpp', hpq', hqq', sl, sl', e₁, hl, hk, hw,
      hw'⟩ :=
    exists_isCleanSlab_loop (T := B₁) (T' := B₁') (r := r) (u := r / 4)
      (by rw [hB₁.width_eq, hB₁.height_eq]; exact hc') hu0 (by linarith) hr1 ho hfree'
      (hring.of_isMoveOf h18 hJ hJ' hB₁') (e.of_isMoveOf h2u hJ hB₁ hB₁')
  obtain ⟨aU, cU, aL, cL, U, L, T₀, T₂, -, i₀, i₂, -, hL, m₀, m₂, -⟩ :=
    exists_isMidInsertion_of_isCleanSlab false sl sl' sl' hpp' hpq' hqq' e₁ e₁ hl
  rw [hw] at m₀
  rw [hw'] at m₂
  exact ⟨aU, cU, aL, cL, U, L, k, T₀, T₂, (hB₁.1.trans i).trans i₀, (hB₁'.1.trans i').trans i₂,
    by omega, m₀, m₂⟩

end Skein.Bigon

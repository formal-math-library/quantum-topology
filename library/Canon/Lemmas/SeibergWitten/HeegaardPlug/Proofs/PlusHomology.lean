/-
Complexes of monopoles that contain larger and larger parts of the plus complex of a diagram.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ModTwo
import Canon.Lemmas.MonopoleFloer.Levels.PlusSequence
import Canon.Lemmas.MonopoleFloer.ModTwo.Complex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiagramChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlugSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlusParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToHomology
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlugNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscs

/-!
# The plus complex of a generic diagram in complexes of monopoles

For a plug with a long orbit the complexes of the monopoles, for large multiples of its field,
contain the part of the plus complex of the diagram below a level that grows with the orbit.  Longer
and longer orbits give the whole plus complex.  The levels of the complexes for two such orbits
agree up to factors near one.

## Main results

* `SeibergWitten.HeegaardPlug.IsGenericDiagram.exists_isLogSequence`: the complexes for longer and
  longer orbits.
* `SeibergWitten.HeegaardPlug.IsGenericDiagram.nonempty_addEquiv_modTwo`: the plus homology modulo
  two.
-/

open FloerAnalysis HeegaardFloer Filter Manifold MonopoleFloer Set SymmetricProductSpace Topology
open MonopoleFloer.LevelComplex FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Polynomial

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o}

/-- Numbers that are much smaller than the length of the long orbit. -/
private theorem tendsto_div_exp {κ : ℝ} (hκ : κ < 1) {T a : ℕ → ℝ} (hT : ∀ k, 6 < T k)
    (hlim : Tendsto T atTop atTop) (ha : ∀ k, T k / 2 - 4 < a k) :
    Tendsto (fun k => a k / Real.exp (κ * Real.log (T k / T 0))) atTop atTop := by
  have h0 := hT 0
  have h1 : Tendsto (fun k => T k / T 0) atTop atTop := hlim.atTop_div_const (by linarith)
  have h2 : Tendsto (fun k => (T k / T 0) ^ (1 - κ) * (T 0 / 2 - 4 / (T k / T 0))) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.2 hκ)).comp h1).atTop_mul_pos (C := T 0 / 2 - 0)
      (by linarith) (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1))
  refine tendsto_atTop_mono (fun k => ?_) h2
  have hk := hT k
  have h3 : 0 < T k / T 0 := div_pos (by linarith) (by linarith)
  rw [mul_comm κ, ← Real.rpow_def_of_pos h3, le_div_iff₀ (Real.rpow_pos_of_pos h3 _),
    mul_right_comm, ← Real.rpow_add h3, sub_add_cancel, Real.rpow_one]
  refine le_trans (le_of_eq ?_) (ha k).le
  field_simp

/-- **Complexes for longer and longer orbits.**  The “to” homology is that of a complex from which
a sequence of families of complexes starts, and complexes of the later families are close to such
that contain large parts of the plus complex of the diagram over `R`. -/
theorem IsGenericDiagram.exists_isLogSequence (hE : IsGenericDiagram E) {R : Type*} [CommRing R]
    [IsDomain R] [Fact (∀ u : Rˣ, u * u = 1)] {or : E.Orientations} (hR : HasPlugCounts or s R)
    {V : ModuleCat.{0} ℤ[X]} (hV : IsCheckHomology o s V) :
    ∃ (N : ℕ) (K₀ : LevelComplex N ℤ) (D : ℕ → ℝ → ℝ → Set (LevelComplex N ℤ)) (θ a : ℕ → ℝ)
      (A : E.spinGenerators s → ℝ),
      Nonempty (polynomialHomology K₀.action K₀.differential ≃ₗ[ℤ[X]] V) ∧ IsLogSequence K₀ D θ ∧
      (∀ r δ, ∀ K ∈ D 0 r δ, Finite K.Generator) ∧ (∀ x, 0 ≤ A x) ∧ (∀ k, 0 ≤ a k) ∧
      Tendsto (fun k => a k / Real.exp (2 * ∑ i ∈ Finset.range k, θ i)) atTop atTop ∧
      (∀ x y n, discCount or s x y n ≠ 0 → A y < A x + n) ∧
      ∀ k, ∃ d : E.spinGenerators s × ℕ → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop,
        ∀ δ > 0, ∃ K ∈ D k r δ, ∃ K' : LevelComplex N R,
          (∀ q, IsClose S q (1 / (k + 1) + η) (K.map (Int.castRingHom R)) K') ∧
            ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (w : _) (ε : _),
              IsPlusPart A (fun x y n => (discCount or s x y n : R)) d S (a k) η (K'.twist hσ) w
                ε := by
  have hfin := AnalyticBridge.finite_generator E
  obtain ⟨c, hz, hc⟩ := exists_isPlugDiagram E
  obtain ⟨κ, T, thin, A, l, m, ⟨hκ, hT, hlim, hrate, hratio⟩, hA, hgrow, ⟨hl, hla⟩, hm, hm1, hs⟩ :=
    exists_plugSequence hE s hc hz
  have hT6 (k : ℕ) : 6 < T k := by linarith [(hT k).1]
  have hm0 (y : Y) (h : m y = 0) : False := by simpa [h] using hm1 y
  -- the fields
  have ha (k : ℕ) : ∃ a ∈ Ioo (T k / 2 - 4) (T k / 2 - 3), ∀ (x : E.spinGenerators s) (i : ℕ),
      (A k 0).action x.1.1 + i ≠ a := by
    obtain ⟨a, ha, h⟩ := ((countable_range fun p : E.spinGenerators s × ℕ =>
      (A k 0).action p.1.1.1 + p.2).dense_compl ℝ).exists_mem_open isOpen_Ioo
        (nonempty_Ioo.2 (show T k / 2 - 4 < T k / 2 - 3 by linarith))
    exact ⟨a, h, fun x i hi => ha ⟨(x, i), hi⟩⟩
  choose a haT ha using ha
  have hmild (k n : ℕ) : (A k n).HasMildZeros := by
    obtain ⟨F, v, hF, h0, -⟩ := hgrow k n 0
    exact h0 ▸ hF.hasMildZeros
  choose n hn using fun k : ℕ => exists_plusParts (s := s) hE (hc _ (hT6 k) (hT k).2) hz (hA k).1
    (hA k).2.2.2.2.2 (hA k).2.1 (hA k).2.2.1 (hA k).2.2.2.1 (hmild k) (hA k).2.2.2.2.1
    (by linarith [hT6 k]) (show a k + 1 < T k / 2 - 2 by linarith [(haT k).2])
    (fun x => (hl k 0 x.1).trans_le ((hla k x.1).trans (haT k).1.le)) (ha k) hR hm hm1
    (ζ := 1 / (k + 1)) (by positivity)
  choose F v hF hF0 hF1 hv using fun k => hgrow k (n k) (n (k + 1))
  -- the data
  choose P hP hd using fun k => exists_isFieldPath (A k (n k)).toExactField hm hm0
  choose b hb using fun k => (A k (n k)).exists_isZeroEnergy hm hm0
  obtain ⟨N, hev, hNP, hN0, hK⟩ := (hP 0).exists_isClose (hmild 0 _) (hs 0 _ _ (hP 0) (hd 0)) hV
  obtain ⟨K₀, e, hK₀, hclose⟩ := hK (b 0)
  have hN (k : ℕ) : ((P k).datum 0).HasDegreePeriod N :=
    hasDegreePeriod_of_direction_eq ((hd k).trans (hd 0).symm) hNP
  replace hN0 (k : ℕ) (h : ((P k).datum 0).HasDegreePeriod 0) : N = 0 :=
    hN0 (hasDegreePeriod_of_direction_eq ((hd 0).trans (hd k).symm) h)
  -- the complexes that contain the plus complex
  choose G₀ Q b' hG hQ hQN hPQ d hQd using fun k => hn k (P k) (hP k) (hd k)
    (hs k _ _ (hP k) (hd k)) (b k) (hb k) N hev (hN k) (hN0 k)
  have hmono {P : DataPath Y} {b : ℝ} (r : ℝ) : Monotone (reebComplexes P N b r) :=
    P.opposite.monotone_complexes _ _ _ _ _ _
  have hPne (k : ℕ) := (hP k).eventually_nonempty (hmild k _) (hN k) (b k)
  have hQne (k : ℕ) := (hQ k).eventually_nonempty (hG k) (hQN k) (b' k)
  have hT0 (k : ℕ) : 0 < T k := by linarith [hT6 k]
  have hθ (k : ℕ) : 0 ≤ κ * Real.log (T (k + 1) / T k) / 2 := by linarith [hrate k]
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, κ * Real.log (T (i + 1) / T i) / 2 =
      κ * Real.log (T k / T 0) / 2 := by
    induction k with
    | zero => simp [(hT0 0).ne']
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← add_div, ← mul_add,
        ← Real.log_mul (div_pos (hT0 _) (hT0 _)).ne' (div_pos (hT0 _) (hT0 _)).ne',
        mul_comm (T k / T 0), div_mul_div_cancel₀ (hT0 k).ne']
  have hself (k : ℕ) :
      AreLogClose (reebComplexes (Q k) N (b' k)) (reebComplexes (Q k) N (b' k)) 0 0 := by
    simpa using (hPQ k).symm.trans le_rfl le_rfl (hPQ k) (hPne k) hmono hmono hmono
  refine ⟨N, K₀, fun k => reebComplexes (Q k) N (b' k),
    fun k => κ * Real.log (T (k + 1) / T k) / 2, a, fun x => ((points x.1.1).map l).sum, e,
    ⟨hK₀, fun S hS V => ?_, hQne, fun k r => hmono r, hθ, ?_, hself, fun k => ?_⟩, ?_,
    fun x => ?_, fun k => by linarith [(haT k).1, (hT k).1], ?_, fun x y n h => ?_, fun k =>
      ⟨d k, fun S hS η hη => ?_⟩⟩
  · obtain ⟨W, hW⟩ := hK₀ S hS
    obtain ⟨C, hC⟩ := exists_forall_isClose_of_areLogClose hS
      (V := max V W) (fun k hk x hx => (hW k hk x hx).trans (le_max_right _ _)) (hPne 0) hmono
      (hclose S hS)
    obtain ⟨η, hη, -, h⟩ := hC _ 0 0 hmono (by simp) (by simp) (hPQ 0)
    exact ⟨η, hη, h.mono fun r ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun K hK =>
      (h K hK).mono subset_rfl (by linarith [le_max_left V W]) le_rfl⟩⟩
  · have h1 := (((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul κ).div_const 2
    rwa [Real.log_one, mul_zero, zero_div] at h1
  · have h2 := (hF k).areLogClose (hF0 k ▸ hP k) (hF1 k ▸ hP (k + 1))
      ((hd (k + 1)).trans (hd k).symm) (hF0 k ▸ (hd k).symm ▸ hb k)
      (hF1 k ▸ (hd k).symm ▸ hb (k + 1)) (hN k) (hN0 k)
    rw [hv] at h2
    simpa using ((hPQ k).symm.trans le_rfl (hθ k) h2 (hPne k) hmono hmono hmono).trans
      (by simpa using hθ k) le_rfl (hPQ (k + 1)) (hPne (k + 1)) hmono hmono hmono
  · rintro r δ K ⟨q, hq, -, -, hD, -, -, -, i, -⟩
    have := hD.finite_criticalClass
    exact Finite.of_equiv _ i.symm
  · refine (PlugField.action_nonneg (hmild 0 (n 0)) fun h => ?_).trans_eq (hl 0 (n 0) x.1)
    obtain ⟨i, u, hu⟩ := BP.mem_iUnion_of_mem_points x.1.2.1 h
    exact disjoint_left.1 ((hc _ (hT6 0) (hT 0).2).disjoint_upper i) ⟨u, hu⟩ ⟨0, by simp, rfl⟩
  · refine (tendsto_div_exp hκ hT6 hlim fun k => (haT k).1).congr fun k => ?_
    rw [hsum, mul_div_cancel₀ _ two_ne_zero]
  · have h1 := (A 0 0).lt_of_discCount_ne_zero (hc _ (hT6 0) (hT 0).2) hz or (hA 0).2.2.2.1 h
    rwa [hl, hl] at h1
  · have h1 : (fun x : E.spinGenerators s => (A k 0).action x.1.1) =
        fun x => ((points x.1.1).map l).sum := funext fun x => hl k 0 x.1
    refine (hQd k S hS η hη).mono fun r h δ hδ => ?_
    obtain ⟨K, hK, K', h2, h3⟩ := h δ hδ
    exact ⟨K, hK, K', fun q => (h2 q).mono subset_rfl le_rfl (by linarith), h1 ▸ h3⟩

/-- **The plus homology of a generic diagram modulo two** is the reduction of the “to” homology of
the monopoles, for every system of orientations of the discs. -/
theorem IsGenericDiagram.nonempty_addEquiv_modTwo (hE : IsGenericDiagram E) (or : E.Orientations)
    {V : ModuleCat.{0} ℤ[X]} (hV : IsCheckHomology o s V) :
    Nonempty (levelHomology (fun x y n => (discCount or s x y n : ZMod 2)) Flavour.plus.levels ≃+
      ModTwo V) := by
  have hfin := AnalyticBridge.finite_generator E
  have : Fact (∀ u : (ZMod 2)ˣ, u * u = 1) := ⟨by decide⟩
  obtain ⟨N, K₀, D, θ, a, A, ⟨e⟩, hD, hD0, hA, ha, hlim, hc, h⟩ :=
    hE.exists_isLogSequence (hE.hasPlugCounts or (show (2 : ZMod 2) = 0 from rfl)) hV
  obtain ⟨f⟩ := hD.nonempty_levelHomology_addEquiv hA ha hlim
    (fun k : ℕ => ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩)
    tendsto_one_div_add_atTop_nhds_zero_nat (Int.castRingHom (ZMod 2)) hD0
    (c := fun x y n => (discCount or s x y n : ZMod 2))
    (fun x y n hn => by rw [show discCount or s x y n = 0 from if_pos hn, Int.cast_zero])
    (fun x y n hn => hc x y n fun h => hn (by rw [h, Int.cast_zero]))
    (σ := 1) (fun _ => rfl) fun k => by
      obtain ⟨d, hd⟩ := h k
      refine ⟨d, fun S hS η hη => (hd S hS η hη).mono fun r h δ hδ => ?_⟩
      obtain ⟨K, hK, K', h1, σ, hσ, h2⟩ := h δ hδ
      obtain rfl : σ = 1 := Subsingleton.elim _ _
      exact ⟨K, hK, K', h1, h2⟩
  obtain ⟨g⟩ := K₀.nonempty_totalHomology_map_castRingHom
  obtain ⟨e'⟩ := PolynomialHomology.nonempty_addEquiv
    (LinearMap.ext K₀.action_differential : Commute K₀.action K₀.differential)
  obtain ⟨k⟩ := nonempty_modTwo_congr (e'.trans e.toAddEquiv)
  exact ⟨f.trans (g.trans k)⟩

end SeibergWitten.HeegaardPlug

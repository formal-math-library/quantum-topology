/-
The invariant of the coloured link of a tree.
-/
import Canon.Lemmas.Braid.MeridianStrand.HasMeridian
import Canon.Lemmas.Manifold3.SlamDunk.MeridianCarrier
import Canon.Lemmas.Manifold3.SlamDunk.MeridianUnique
import Canon.Lemmas.FurtherNotions.PlumbingWRT.TreeProduct
import Canon.Lemmas.ReshetikhinTuraev.ZeroFramedTrace

/-!
# The coloured link of a tree

The link of a tree is built by adding one meridian at a time.  So it is the closure of a pure braid
in which every new strand goes once around an earlier one, and its coloured invariant is a product
of powers of dimensions and twists over the vertices and of values of Hopf links over the edges.

## Main results

* `ReshetikhinTuraev.exists_isClosedBraidFrom_of_meridians`: the braid and its invariant.
* `ReshetikhinTuraev.endScalar_colouredTrace_of_isChainedLink`: the invariant of the link of a tree.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Limits TensorCat

noncomputable section

universe w v u

namespace ReshetikhinTuraev

open Braid

/-- The trivial braid on one strand closes to the unknot. -/
theorem exists_isClosedBraidFrom_nil : ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    IsClosedBraidFrom ([] : List (Fin (0 + 1 - 1) × Bool)) id K ∧ K.IsotopicB Knot.unknot := by
  have hK := ClosedBraid.isClosedBraidFrom_closedBraid ([] : List (Fin (0 + 1 - 1) × Bool))
    (id : Fin 1 → Fin 1) fun k => ⟨k, .refl _ _, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨_, hK, Knot.Link.equivalent_iff_isotopic.1 ?_⟩
  have h := ClosedBraid.isClosure_of_isClosedBraid ⟨_, hK⟩
  have h1 : BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))) = 1 := map_one _
  exact (h1 ▸ h).equivalent ClosedBraid.isClosure_one_unknot

/-- A braid with as many strands as components is pure, and its slots are the components. -/
theorem slot_eq_of_card {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f lab : Fin n → Fin n}
    (hlab : ∀ a, lab (strandPerm w a) = lab a) (hf : ∀ c, lab (f c) = c) :
    (∀ a, f (lab a) = a) ∧ ∀ a, strandPerm w a = a := by
  have hinj : Function.Injective lab := Finite.injective_iff_surjective.2 fun c => ⟨f c, hf c⟩
  exact ⟨fun a => hinj (hf _), fun a => hinj (hlab a)⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {J : Type*} (V : J → C) [HasBiproduct V]

/-- **Links of meridians.**  A link of the 3-sphere whose first component is an unknot and whose
later components are meridians of earlier ones, with linking number `1`, is the closure of a braid.
Its invariant with framings zero is a product of values of Hopf links over values of unknots. -/
theorem exists_isClosedBraidFrom_of_meridians (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ j, Function.Bijective (algebraMap k (End (V j))))
    (hd : ∀ j, ribbonScalarDim k θ (V j) ≠ 0) {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (h0 : (L.component 0).IsotopicB Knot.unknot.toSphere) (p : (b : Fin m) → Fin (b.val + 1))
    (T : (b : Fin m) → Knot.Tube (L.sublink (Fin.castLEEmb (Nat.succ_le_succ b.isLt.le))))
    (hT : ∀ b, (L.component b.succ).carrier = ((T b).meridian (p b)).carrier)
    (hlk : ∀ b, L.sphereLinkingNumber ((p b).castLE (Nat.succ_le_succ b.isLt.le)) b.succ = 1) :
    ∃ (w : List (Fin (m + 1 - 1) × Bool)) (f lab : Fin (m + 1) → Fin (m + 1))
      (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
      IsClosedBraidFrom w f K ∧ K.toSphere.IsotopicB L ∧ (∀ a, lab (strandPerm w a) = lab a) ∧
        (∀ c, lab (f c) = c) ∧ ∀ col : Fin (m + 1) → J, zeroFramedTrace k θ V w lab col *
            ∏ b, ribbonScalarDim k θ (V (col ((p b).castLE (Nat.succ_le_succ b.isLt.le)))) =
          ribbonScalarDim k θ (V (col 0)) * ∏ b : Fin m, endScalar k (sPairing θ
            (V (col ((p b).castLE (Nat.succ_le_succ b.isLt.le)))) (V (col b.succ))) := by
  induction m with
  | zero =>
    obtain ⟨K, hK, hKu⟩ := exists_isClosedBraidFrom_nil
    have hL : L.component 0 = L := Knot.Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      rfl
    rw [hL] at h0
    refine ⟨[], id, id, K, hK, hKu.toSphere.trans h0.symm,
      fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => rfl, fun col => ?_⟩
    rw [zeroFramedTrace_nil V hθ.1]
    simp
  | succ m ih =>
    obtain ⟨w, f, lab, K, hK, hKL, hlab, hf, hval⟩ := ih (L := L.sublink Fin.castSuccEmb) h0
      (fun b => p b.castSucc) (fun b => (T b.castSucc).copy _ fun _ _ => rfl)
      (fun b => hT b.castSucc) fun b =>
        (L.sphereLinkingNumber_sublink Fin.castSuccEmb _ _).trans (hlk b.castSucc)
    -- the last meridian, in space
    set j : Fin (m + 1) := p (Fin.last m)
    obtain ⟨K₁, K₁', hK₁, hm, hK₁'⟩ := Knot.Link.exists_hasMeridian_of_carrier_eq
      ((T (Fin.last m)).copy (L.sublink Fin.castSuccEmb) fun _ _ => rfl) j (hT (Fin.last m))
      (hlk (Fin.last m))
    have hKK₁ : K.IsotopicB K₁ := Knot.Link.isotopic_of_isotopic_toSphere (hKL.trans hK₁.symm)
    -- its parent is moved to the last slot
    obtain ⟨w', f', K', lab', k', hK', hKK', hlab', hf', -, hk', hk'n⟩ :=
      hK.exists_last_slot (m - (f j).val) hlab hf (f j) (by have := (f j).isLt; omega)
    obtain ⟨hfl', hpure'⟩ := slot_eq_of_card hlab' hf'
    have hlast : k' = Fin.last m := Fin.ext (by simpa using hk'n)
    have hj : f' j = Fin.last m := by
      rw [← hlast, ← hfl' k', hk', hf]
    have hlj : lab' (Fin.last m) = j := by rw [← hlast, hk', hf]
    obtain ⟨L₁, L₂, L', hL₁, hL₂, hL', hcl⟩ := MeridianStrand.exists_hasMeridian_of_twisted w'
      (Fin.last m) rfl (hpure' _) hK' hj
    have hLK : L₂.IsotopicB K₁' :=
      Knot.Link.HasMeridian.isotopicB (hL₁.symm.trans (hKK'.symm.trans hKK₁)) hL₂ hm
    refine ⟨_, _, Fin.snoc (α := fun _ => Fin (m + 1 + 1)) (fun a => (lab' a).castSucc)
      (Fin.last (m + 1)), L', hcl, (hL'.symm.trans hLK).toSphere.trans hK₁', fun a => ?_,
      fun c => ?_, fun col => ?_⟩
    · induction a using Fin.lastCases with
      | last => rw [MeridianStrand.strandPerm_twisted_last]
      | cast a =>
        rw [MeridianStrand.strandPerm_twisted_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hlab']
    · induction c using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_last]
      | cast c => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hf']
    · have h2 := zeroFramedTrace_twisted V hθ.1 h1 hV w' (Fin.last m) rfl hlab' col (hd _)
      have h3 := hval fun c => col c.castSucc
      rw [hlj, ← zeroFramedTrace_of_isotopicB V hθ hV hK hK' hKK' hlab hf hlab' hf'] at h2
      have key : ∀ {X Y P H q h d : k}, q ≠ 0 → X = h / q * Y → Y * P = d * H →
          X * (P * q) = d * (H * h) := fun {X Y P H q h d} hq e₁ e₂ => by
        rw [e₁]
        field_simp
        linear_combination h * e₂
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      exact key (hd _) h2 h3

open Classical in
/-- **The coloured link of a tree.**  The invariant of a framed link that is chained along a tree,
with linking number `1` for every edge. -/
theorem endScalar_colouredTrace_of_isChainedLink (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ j, Function.Bijective (algebraMap k (End (V j))))
    (hd : ∀ j, ribbonScalarDim k θ (V j) ≠ 0) {N n : ℕ} {G : SimpleGraph (Fin n)}
    {w : List (Fin (N - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {e : Fin n → Component w} (h : IsFramedClosure w L e) (hG : Plumbing.IsChainedLink G L.toLink)
    (hlk : ∀ i j, G.Adj i j → L.toLink.sphereLinkingNumber i j = 1) (col : Fin n → J) :
    endScalar k (braidClosureValue.colouredTrace θ V w (col ∘ h.equiv.symm)) =
      (∏ v, ribbonScalarDim k θ (V (col v)) ^ (1 - ((G.neighborSet v).ncard : ℤ)) *
          twistScalar k θ (V (col v)) ^ L.framing v) *
        ∏ q ∈ Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2 ∧ G.Adj q.1 q.2,
          endScalar k (sPairing θ (V (col q.1)) (V (col q.2))) := by
  obtain ⟨hT, L', σ, hiso, hstep⟩ := hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    have := hT.connected.nonempty
    exact Nat.exists_eq_succ_of_ne_zero (Fin.pos (Classical.arbitrary (Fin n))).ne'
  choose T p hadj hT' using fun b : Fin m => (hstep b.succ).2 (Nat.succ_ne_zero _)
  obtain ⟨w', f', lab', K, hK, hKL, hlab', hf', hval⟩ :=
    exists_isClosedBraidFrom_of_meridians V hθ h1 hV hd (L := L'.reindex σ) ((hstep 0).1 rfl) p
      (fun b => (T b).copy _ fun _ _ => rfl) hT' fun b => by
        rw [Knot.Link.sphereLinkingNumber_reindex, ← hiso.sphereLinkingNumber_eq]
        exact hlk _ _ (hadj b)
  -- the given braid, with the components in the order of the tree
  obtain ⟨f, L₀, hcb, hL₀, he, -⟩ := id h
  have hf : ∀ c, h.label (f c) = c := fun c => by
    rw [IsFramedClosure.label, ← he c]
    exact h.equiv.symm_apply_apply c
  have hcb' : IsClosedBraidFrom w (f ∘ σ) (L₀.reindex σ) := ⟨fun a => by
    obtain ⟨c, hc, huniq⟩ := hcb.1 a
    refine ⟨σ.symm c, by simpa using hc, fun c' hc' => ?_⟩
    rw [← huniq (σ c') hc', Equiv.symm_apply_apply], fun c t => hcb.2 (σ c) t⟩
  have hKL₀ : K.IsotopicB (L₀.reindex σ) := Knot.Link.isotopic_of_isotopic_toSphere
    (hKL.trans ((hiso.symm.trans hL₀).sublink σ.toEmbedding))
  have h2 := hval (col ∘ σ)
  rw [zeroFramedTrace_of_isotopicB V hθ hV hK hcb' hKL₀ hlab' hf' (lab' := σ.symm ∘ h.label)
    (fun a => congrArg σ.symm (h.label_strandPerm a)) (fun c => by simp [hf]) (col ∘ σ),
    zeroFramedTrace_comp_equiv] at h2
  have hp : ∀ b, ((p b).castLE (Nat.succ_le_succ b.isLt.le) : Fin (m + 1)).val ≤ b.val := fun b =>
    Nat.lt_succ_iff.1 (p b).isLt
  have hE : ∏ v, ribbonScalarDim k θ (V (col v)) ^ (G.neighborSet v).ncard =
      (∏ b, ribbonScalarDim k θ (V (col (σ ((p b).castLE (Nat.succ_le_succ b.isLt.le)))))) *
        ∏ b : Fin m, ribbonScalarDim k θ (V (col (σ b.succ))) := by
    rw [FurtherNotions.PlumbingWRT.prod_pow_ncard_neighborSet,
      FurtherNotions.PlumbingWRT.prod_edges_eq_prod_parents hT σ _ hp hadj
        (fun u v => ribbonScalarDim k θ (V (col u)) * ribbonScalarDim k θ (V (col v)))
        fun u v => mul_comm _ _, Finset.prod_mul_distrib]
  have hS : ∏ q ∈ Finset.univ.filter fun q : Fin (m + 1) × Fin (m + 1) =>
        q.1 < q.2 ∧ G.Adj q.1 q.2, endScalar k (sPairing θ (V (col q.1)) (V (col q.2))) =
      ∏ b, endScalar k (sPairing θ (V (col (σ ((p b).castLE (Nat.succ_le_succ b.isLt.le)))))
        (V (col (σ b.succ)))) := by
    rw [← FurtherNotions.PlumbingWRT.prod_edges_eq_prod_parents hT σ _ hp hadj
      (fun u v => endScalar k (sPairing θ (V (col u)) (V (col v))))
      fun u v => congrArg _ (sPairing_symm θ _ _), Finset.prod_filter, Fintype.prod_prod_type]
  have hD : ∏ v, ribbonScalarDim k θ (V (col v)) ^ (1 - ((G.neighborSet v).ncard : ℤ)) =
      (∏ v, ribbonScalarDim k θ (V (col v))) /
        ∏ v, ribbonScalarDim k θ (V (col v)) ^ (G.neighborSet v).ncard := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [zpow_sub₀ (hd _), zpow_one, zpow_natCast]
  have key : ∀ {t X P Q H d : k}, P ≠ 0 → Q ≠ 0 → X * P = d * H →
      t * X = d * Q / (P * Q) * t * H := fun {t X P Q H d} hP hQ e => by
    field_simp
    linear_combination t * e
  rw [endScalar_colouredTrace_eq V h1 hV h, Finset.prod_mul_distrib, hD, hE, hS,
    ← Equiv.prod_comp σ fun v => ribbonScalarDim k θ (V (col v)),
    Fin.prod_univ_succ fun v => ribbonScalarDim k θ (V (col (σ v)))]
  exact key (Finset.prod_ne_zero_iff.2 fun _ _ => hd _)
    (Finset.prod_ne_zero_iff.2 fun _ _ => hd _) h2

end ReshetikhinTuraev

end

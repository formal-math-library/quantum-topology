/-
The numbers of holomorphic discs, with their signs, in monopole complexes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.MonopoleFloer.Signs.TurnSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscSums
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SignedShifts
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalSum

/-!
# The numbers of discs with their signs

The data near a generator of a diagram have single generators with its labels.  Let the
differentials between them be sums over rigid discs, with the signs of the discs and of the labels.
Then these data show the signed numbers of discs.

## Main result

* `SeibergWitten.HeegaardPlug.hasOfficialCounts_of_hasCurveSum`: **the signed numbers of discs** out
  of sums over curves.
-/

open Filter Finsupp FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The labels of one generator have degrees of the same parity. -/
private theorem castHom_eq {J : Type*} {N : ℕ} (hN : Even N) {d : J × ℕ → ZMod N}
    (hd : ∀ x k, d (x, k + 1) = d (x, k) + 2) (x : J) (k : ℕ) :
    ZMod.castHom hN.two_dvd (ZMod 2) (d (x, k)) =
      ZMod.castHom hN.two_dvd (ZMod 2) (d (x, 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hd, map_add, ih, map_ofNat, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, add_zero]

/-- Signs that alternate along the discs, or do not change, as signs of the degrees. -/
private theorem exists_periodic {J : Type*} {N : ℕ} (hN : Even N) {d : J × ℕ → ZMod N}
    (hd : ∀ x k, d (x, k + 1) = d (x, k) + 2) (σ₀ : ℤˣ) (σ : J → ℤˣ) :
    ∃ (σ' : ZMod N → ℤˣ) (u : J → ℤˣ), Function.Periodic σ' 2 ∧ ∀ l m : J × ℕ, d l = d m + 1 →
      σ l.1 = σ₀ * σ m.1 → σ m.1 = σ' (d l) * (u l.1 * u m.1) := by
  let p (j : ZMod N) : ℤˣ := (-1) ^ (ZMod.castHom hN.two_dvd (ZMod 2) j).val
  have hp (j : ZMod N) : p (j + 1) = -p j := by
    have h (i : ZMod 2) : (-1 : ℤˣ) ^ (i + 1).val = -(-1) ^ i.val := by revert i; decide
    show (-1 : ℤˣ) ^ (ZMod.castHom hN.two_dvd (ZMod 2) (j + 1)).val = _
    rw [map_add, map_one, h]
  have hp2 (j : ZMod N) : p (j + 2) = p j := by
    rw [← one_add_one_eq_two, ← add_assoc, hp, hp, neg_neg]
  have hx (x : J) (k : ℕ) : p (d (x, k)) = p (d (x, 0)) :=
    congrArg (fun i : ZMod 2 => (-1 : ℤˣ) ^ i.val) (castHom_eq hN hd x k)
  have h1 {l m : J × ℕ} (h : d l = d m + 1) : p (d (l.1, 0)) = -p (d (m.1, 0)) := by
    rw [← hx l.1 l.2, ← hx m.1 m.2, h, hp]
  obtain rfl | rfl := Int.units_eq_one_or σ₀
  · refine ⟨1, fun x => if σ x = 1 then 1 else p (d (x, 0)), fun _ => rfl, fun l m hlm hσ => ?_⟩
    simp only [h1 hlm, hσ, one_mul, Pi.one_apply]
    obtain h2 | h2 := Int.units_eq_one_or (σ m.1) <;> simp [h2, Int.units_mul_self]
  · refine ⟨fun j => -p j, fun x => if p (d (x, 0)) = 1 then σ x * p (d (x, 0)) else 1,
      fun j => congrArg Neg.neg (hp2 j), fun l m hlm hσ => ?_⟩
    simp only [show p (d l) = p (d (l.1, 0)) from hx l.1 l.2, h1 hlm, hσ]
    obtain h2 | h2 := Int.units_eq_one_or (p (d (m.1, 0))) <;> simp [h2]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {A : E.spinGenerators s → ℝ} {Q : DataPath Y} {r h : ℝ} {v₀ : Y → Fin 3 → ℝ}
  {v : E.spinGenerators s → Y → Fin 3 → ℝ}
  {lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) → Set (MonopoleFloer.Field Y)}
  {a : ℝ} {or : E.Orientations} {N : ℕ} {d : E.spinGenerators s × ℕ → ZMod N} {σ₀ : ℤˣ}
  {σ : E.spinGenerators s → ℤˣ} {e : E.spinGenerators s × ℕ → ℤˣ}
  {ρ : (Q.datum r).LimitSigns} {κ : (Q.datum r).LimitPath → ℤ}

/-- **The signed numbers of discs** out of sums over curves. -/
theorem hasOfficialCounts_of_hasCurveSum (hE : IsGenericDiagram E) (hN : Even N)
    (hd : ∀ x k, d (x, k + 1) = d (x, k) + 2)
    (hdeg : ∀ l, ∀ z ∈ lab l, IsSmoothField z → (l.degree : ZMod N) = d l.label)
    (hlab : IsLabelling (Q.datum r).isLocalFrameOn (Q.datum r).field lab)
    [Finite {l : E.spinGenerators s × ℕ // A l.1 + l.2 ≤ a}]
    (htame : ∀ x, IsTame (Q.datum r).isLocalFrameOn (Q.datum r).field fun _ => (v x, 0))
    (hlate : ∀ l : E.spinGenerators s × ℕ, A l.1 + l.2 ≤ a →
      ∀ {p} (hp : ∀ k, IsTame (Q.datum r).isLocalFrameOn (Q.datum r).field (p k)),
        (Q.datum r).TendsTo p (v l.1) → ∀ᶠ k in atTop,
          ∃ (X : (Q.datum r).LabelledDatum lab a) (t : _),
            X.toChange = (Q.datum r).lowChange (hp k) h ∧ (∀ g, X.label g = l ↔ g = t) ∧
              X.degree t = 0)
    (hseg : ∀ x, Q.HasSegment r h v₀ (v x) lab a)
    (hsig : ∀ l : E.spinGenerators s × ℕ, A l.1 + l.2 ≤ a → ∀ r₁ > 0,
      (Q.datum r).HasSigns (v l.1) l fun (X : (Q.datum r).LabelledDatum lab a) g μ =>
        X.HasSign ρ κ r₁ (v l.1) g μ)
    (hsame : ∀ l : E.spinGenerators s × ℕ, A l.1 + l.2 ≤ a →
      Q.HasTurnSign r h v₀ (v l.1) (v l.1) lab a ρ κ l 1)
    (hpages : ∀ x, ∃ e' : ℕ → ℤˣ, HasSignedShifts Q r x (v x) lab a ρ κ e' ∧
      ∀ i : ℕ, A x + (i + 1) ≤ a → e' (i + 1) * e' i = e (x, i + 1) * e (x, i))
    (hact : ∀ l m : E.spinGenerators s × ℕ, discCount or s l.1 m.1 (l.2 - m.2) ≠ 0 →
      A m.1 + m.2 < A l.1 + l.2)
    (hσ : ∀ x y n, RigidDisc (s := s) x y n → σ y = σ₀ * σ x)
    (hsum : ∀ l m : E.spinGenerators s × ℕ, l.1 ≠ m.1 → A m.1 + m.2 < A l.1 + l.2 →
      A l.1 + l.2 ≤ a → (Nonempty (RigidDisc l.1 m.1 (l.2 - m.2)) →
        ∃ l' : Fin 2 → GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2),
          (l' 0).label = l ∧ (l' 1).label = m ∧ (l' 0).degree = (l' 1).degree + 1 ∧
            ∀ i, ∃ x ∈ lab (l' i), IsSmoothField x) ∧
      ∃ (b : RigidDisc l.1 m.1 (l.2 - m.2) → Y → Fin 3 → ℝ)
        (c : RigidDisc l.1 m.1 (l.2 - m.2) → ℤˣ),
        (∃ r₁ > 0, Q.HasCurveSum r h v₀ (v m.1) b l m
          (fun v (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v g μ)
          (fun u => σ m.1 * u.sign or * (c u * (e l * e m)))) ∧
        ∀ u, Q.HasTurnSign r h v₀ (v l.1) (b u) lab a ρ κ l (c u) ∧
          Q.HasSegment r h v₀ (b u) lab a ∧ ∀ r₁ > 0, (Q.datum r).HasSigns (b u) l
            fun (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ (b u) g μ) :
    HasOfficialCounts or ℤ Q r v₀ v d lab a := by
  have := AnalyticBridge.finite_generator E
  have (x y : E.spinGenerators s) (n : ℤ) : Finite (RigidDisc x y n) := hE.finite_rigidDisc x y n
  let V := {l : E.spinGenerators s × ℕ // A l.1 + l.2 ≤ a}
  let I := {p : V × V // A p.2.1.1 + p.2.1.2 < A p.1.1.1 + p.1.1.2}
  have hsum' (p : I) : ∃ (b : RigidDisc p.1.1.1.1 p.1.2.1.1 (p.1.1.1.2 - p.1.2.1.2) →
      Y → Fin 3 → ℝ) (c : RigidDisc p.1.1.1.1 p.1.2.1.1 (p.1.1.1.2 - p.1.2.1.2) → ℤˣ),
      (∃ r₁ > 0, Q.HasCurveSum r h v₀ (v p.1.2.1.1) b p.1.1.1 p.1.2.1
        (fun v (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ v g μ)
        (fun u => σ p.1.2.1.1 * u.sign or * (c u * (e p.1.1.1 * e p.1.2.1)))) ∧
      ∀ u, Q.HasTurnSign r h v₀ (v p.1.1.1.1) (b u) lab a ρ κ p.1.1.1 (c u) ∧
        Q.HasSegment r h v₀ (b u) lab a ∧ ∀ r₁ > 0, (Q.datum r).HasSigns (b u) p.1.1.1
          fun (X : (Q.datum r).LabelledDatum lab a) g μ => X.HasSign ρ κ r₁ (b u) g μ := by
    by_cases h1 : p.1.1.1.1 = p.1.2.1.1
    swap
    · exact (hsum _ _ h1 p.2 p.1.1.2).2
    have : IsEmpty (RigidDisc p.1.1.1.1 p.1.2.1.1 (p.1.1.1.2 - p.1.2.1.2)) := by
      rw [h1]
      exact isEmpty_rigidDisc_self _ _
    refine ⟨isEmptyElim, isEmptyElim, ⟨1, one_pos, DataPath.hasCurveSum_of_isEmpty hlab (htame _)
      p.1.1.2 p.1.2.2 (fun l' h2 h3 hdl => ?_) (hlate _ p.1.2.2) _ _ _⟩, isEmptyElim⟩
    -- the degrees of one generator have the same parity
    by_contra! h4
    have h5 (k) : ((l' k).degree : ZMod N) = d (l' k).label := by
      obtain ⟨z, hz, hzs⟩ := h4 k
      exact hdeg _ z hz hzs
    have h6 := congrArg (ZMod.castHom hN.two_dvd (ZMod 2)) (h5 0)
    rw [hdl, Int.cast_add, h5 1, h2, h3, Int.cast_one, map_add, map_one,
      castHom_eq hN hd p.1.1.1.1 p.1.1.1.2, h1, castHom_eq hN hd p.1.2.1.1 p.1.2.1.2] at h6
    simp at h6
  choose b c hs hc using hsum'
  choose R₁ hR₁ hs using hs
  choose hc hc' using hc
  choose R₂ hR₂ hc using hc
  choose R₃ hR₃ hsame using fun l : V => hsame l.1 l.2
  choose e' hpages he' using hpages
  choose R₄ hR₄ hpages using hpages
  -- one radius for all signs
  have hle {R : ℝ} (h : 0 < R) : ∀ᶠ r₀ in 𝓝[>] (0 : ℝ), r₀ ≤ R :=
    (eventually_le_nhds h).filter_mono nhdsWithin_le_nhds
  obtain ⟨r₀, ⟨h1, h2, h3, h4⟩, hr₀⟩ := (((eventually_all.2 fun p => hle (hR₁ p)).and
    ((eventually_all.2 fun p => eventually_all.2 fun u => hle (hR₂ p u)).and
      ((eventually_all.2 fun l => hle (hR₃ l)).and (eventually_all.2 fun x => hle (hR₄ x))))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hm {R : ℝ} (h : r₀ ≤ R) (v) (X : (Q.datum r).LabelledDatum lab a) (g μ)
      (h' : X.HasSign ρ κ r₀ v g μ) : X.HasSign ρ κ R v g μ := h'.mono h
  choose N₁ k1 using fun p : I => ((hs p).mono (hm (h1 p))).exists_nets p.1.1.2
    (fun u => (hc p u).mono (hm (h2 p u))) (hseg _) (hseg _) (fun u => (hc' p u).1)
    (fun u => (hc' p u).2 r₀ hr₀) (hsig _ p.1.2.2 r₀ hr₀) ((hsame p.1.2).mono (hm (h3 _)))
  choose N₂ k2 using fun l : V => (hsame l).mono (hm (h3 l))
  obtain ⟨N', hN'⟩ := DataPath.exists_nets_forall (lab := lab) (a := a) (h := h) (Sum.elim N₁ N₂)
  intro q₀ q hq₀ hq h₀ hadm
  obtain ⟨σ', u, hσ', hu⟩ := exists_periodic hN hd σ₀ σ
  filter_upwards [eventually_all.2 fun p : I => k1 p ⟨hq₀, h₀⟩ ⟨hq p.1.1.1.1, hadm _⟩
      ⟨hq p.1.2.1.1, hadm _⟩,
    eventually_all.2 fun l : V => k2 l ⟨hq₀, h₀⟩ ⟨hq l.1.1, hadm _⟩ ⟨hq l.1.1, hadm _⟩,
    eventually_all.2 fun x => (hseg x).eventually_exists_isNormalAlong N' ⟨hq₀, h₀⟩ ⟨hq x, hadm x⟩,
    eventually_all.2 fun l : V => hsig l.1 l.2 r₀ hr₀ ⟨hq l.1.1, hadm _⟩,
    eventually_all.2 fun x => hpages x (q x) (hq x) (hadm x)] with i k1 k2 k3 k4 k5
  choose p τ hτ k5 using k5
  refine ⟨p, τ, hτ, fun X₀ X hX₀ hX => ?_⟩
  choose hδ hK hP using fun x => k3 x X₀ (X x) hX₀ (hX x).1
  choose K hK using hK
  choose P hP using hP
  refine ⟨K, P, fun x => (hK x).1, fun x => (hP x).1, fun y hy => ?_⟩
  have hy' (l : V) (j) : (X l.1.1).label j = l.1 ↔ j = y l.1.1 l.1.2 :=
    ⟨(hy _ _ l.2).2.2 j, fun h => h ▸ (hy _ _ l.2).1⟩
  choose! μ hμ using fun (l : E.spinGenerators s × ℕ) (hl : A l.1 + l.2 ≤ a) =>
    k4 ⟨l, hl⟩ (X l.1) (hX _).1 _ ((hy' ⟨l, hl⟩ _).2 rfl)
  refine ⟨σ', fun l => e l * μ l * u l.1, hσ', fun x => ?_, fun x k hk => ?_, fun l m hl hm => ?_⟩
  · exact (k5 x (X x) (hX x).1 (hX x).2.1 (hX x).2.2).1
  · have hk' : A x + ((k + 1 : ℕ) : ℝ) ≤ a := by push_cast; exact hk
    have hk0 : A x + (k : ℝ) ≤ a := by linarith
    have j1 := (k5 x (X x) (hX x).1 (hX x).2.1 (hX x).2.2).2 k _ _ _ _ hk (hy x (k + 1) hk').1
      (hy x k hk0).1 ((hμ (x, k + 1) hk').mono (h4 x)) ((hμ (x, k) hk0).mono (h4 x))
    have j2 : (u x : ℤ) * u x = 1 := Int.units_coe_mul_self _
    rw [Int.cast_id, j1, he' x k hk]
    push_cast
    linear_combination -(e (x, k + 1) * e (x, k) * μ (x, k + 1) * μ (x, k) : ℤ) * j2
  have j1 : P m.1 (K m.1 (single (y m.1 m.2) 1)) (y m.1 m.2) = 1 := by
    refine (k2 ⟨m, hm⟩ X₀ (X m.1) (X m.1) _ _ (μ m) (μ m) hX₀ (hX _).1 (hX _).1
      (hN' (.inr ⟨m, hm⟩) (hK m.1)) (hN' (.inr ⟨m, hm⟩) (hP m.1)) (hy' ⟨m, hm⟩) (hy' ⟨m, hm⟩)
      (hμ m hm) (hμ m hm)).trans ?_
    rw [one_mul, Int.units_coe_mul_self]
  rw [Int.cast_id, j1, one_mul]
  by_cases hlm : A m.1 + m.2 < A l.1 + l.2
  · let p : I := ⟨(⟨l, hl⟩, ⟨m, hm⟩), hlm⟩
    have j2 := k1 p X₀ (X l.1) (X m.1) _ _ (μ l) (μ m) hX₀ (hX _).1 (hX _).1
      (hN' (.inl p) (hK l.1)) (hN' (.inl p) (hP m.1)) (hy' ⟨l, hl⟩) (hy l.1 l.2 hl).2.1
      (hy' ⟨m, hm⟩) (hy m.1 m.2 hm).2.1 (hμ l hl) (hμ m hm)
    have j3 : ∑ᶠ w : RigidDisc l.1 m.1 (l.2 - m.2),
        (σ m.1 * w.sign or * (c p w * (e l * e m)) * c p w : ℤ) =
          σ m.1 * (e l * e m) * discCount or s l.1 m.1 (l.2 - m.2) := by
      rw [hE.discCount_eq_finsum, mul_finsum]
      refine finsum_congr fun w => ?_
      have j3 : (c p w : ℤ) * c p w = 1 := Int.units_coe_mul_self _
      linear_combination (σ m.1 * w.sign or * (e l * e m) : ℤ) * j3
    have j4 : σ m.1 * discCount or s l.1 m.1 (l.2 - m.2) =
        σ' (d l) * (u l.1 * u m.1) * discCount or s l.1 m.1 (l.2 - m.2) := by
      obtain h0 | ⟨⟨w⟩⟩ := isEmpty_or_nonempty (RigidDisc l.1 m.1 (l.2 - m.2))
      · rw [hE.discCount_eq_finsum, finsum_of_isEmpty, mul_zero, mul_zero]
      · have hne : l.1 ≠ m.1 := fun h => by
          rw [h] at w
          exact (isEmpty_rigidDisc_self _ _).false w
        obtain ⟨l', rfl, rfl, hl', hz⟩ := (hsum l m hne hlm hl).1 ⟨w⟩
        choose z hz hzs using hz
        rw [hu _ _ (by rw [← hdeg _ _ (hz 0) (hzs 0), hl', Int.cast_add, hdeg _ _ (hz 1) (hzs 1),
          Int.cast_one]) (by rw [hσ _ _ _ w, ← mul_assoc, Int.units_mul_self, one_mul])]
        push_cast
        ring
    refine (j2.trans (congrArg (· * _) j3)).trans ?_
    push_cast
    linear_combination (e l * e m * μ l * μ m : ℤ) * j4
  · have j2 : P m.1 (X₀.counted.differential (K l.1 (single (y l.1 l.2) 1))) (y m.1 m.2) = 0 := by
      by_contra j2
      obtain ⟨K', hK'⟩ := (hK l.1).1.exists_inverse
      obtain ⟨P', hP'⟩ := (hP m.1).1.exists_inverse
      have hla : A ((X l.1).label (y l.1 l.2)).1 + ((X l.1).label (y l.1 l.2)).2 ≤ a := by
        rw [(hy l.1 l.2 hl).1]
        exact hl
      have j3 : K l.1 ((X l.1).counted.differential (single (y l.1 l.2) 1)) =
          X₀.counted.differential (K l.1 (single (y l.1 l.2) 1)) := hK'.comp_differential _ hla
      rw [← j3] at j2
      obtain ⟨-, j4⟩ | ⟨j4, -⟩ := (((hδ l.1).comp hK'.isClusterMap).comp hP'.isClusterMap)
        (y l.1 l.2) hla (y m.1 m.2) j2
      · rw [(hy l.1 l.2 hl).2.1, (hy m.1 m.2 hm).2.1] at j4
        omega
      · rw [(hy l.1 l.2 hl).1, (hy m.1 m.2 hm).1] at j4
        exact hlm j4
    rw [j2, show discCount or s l.1 m.1 (l.2 - m.2) = 0 from by_contra fun h => hlm (hact l m h),
      Int.cast_zero, mul_zero]

end SeibergWitten.HeegaardPlug

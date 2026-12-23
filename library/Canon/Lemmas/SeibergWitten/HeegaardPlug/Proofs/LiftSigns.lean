/-
The signs of all lifts of the generators.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.EvenTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.HalfwayPartner
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LiftPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField

/-!
# The signs of all lifts

A rigid disc leads to one lift of a generator and begins at any lift of another one. So the signs of
the monopoles near all lifts are compared with those of one lift for each generator. If the curves
of the diagram are an even pair, then the signs of the turns between the lifts leave signs of the
labels.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_hasTurnSign`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerTheory.TorsionNonvanishing (IsEvenPair)
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates of a tuple in the collars are unique up to full turns. -/
private theorem IsPlugDiagram.exists_eq_add_mul {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : ℕ} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T w δ₀ : ℝ}
    {P : Fin g ⊕ Fin g → ℂ → S} (hD : IsPlugDiagram a b c T) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hδ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j)) {x' y' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ SymmetricProductSpace.points x)
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points x) :
    ∃ n : Fin g ⊕ Fin g → ℤ, y' = fun j => x' j + n j * w := by
  have h0 (t : ℝ) : |(t : ℂ).im| < δ₀ := by simpa using hδ
  have h1 (j) (t : ℝ) : P j t ∈ range (Sum.elim a b j) := ((hP j).mem_iff _ (h0 t)).2 (by simp)
  suffices h : ∀ j, ∃ n : ℤ, y' j = x' j + n * w from
    ⟨fun j => (h j).choose, funext fun j => (h j).choose_spec⟩
  intro j
  obtain ⟨i, hi, h⟩ := (hD.mem_points_iff hx hδ hP hx' j _).1 (hy' j)
  obtain rfl : i = j := by
    by_contra hne
    have h2 : Disjoint (range (Sum.elim a b i)) (range (Sum.elim a b j)) := by
      cases i <;> cases j
      · exact hD.isCurveFamily_lower.disjoint fun h => hne (congrArg _ h)
      · norm_num [zeroSign] at hi
      · norm_num [zeroSign] at hi
      · exact hD.isCurveFamily_upper.disjoint fun h => hne (congrArg _ h)
    exact disjoint_left.1 h2 (h1 i _) (h ▸ h1 j _)
  obtain ⟨n, hn⟩ := ((hP i).eq_iff _ _ (h0 _) (h0 _)).1 h.symm
  exact ⟨n, by exact_mod_cast hn⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (hmc : HoldsForFineFields F w A P ν ε δ fun _ N =>
    ∀ j, ∀ y ∈ (N.handle j).target, m y = ![-1, 0, 0])
  {or : E.Orientations} (Ω : StripSigns E or P ν δ₀)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx ha hm hm1 hmc

/-- **The signs of all lifts.**  Let the disc `q` begin at the lift `b q`.  The signs of the lines
and those of the turns from the lifts `x'` to `b q` give one sign `e` for each label. -/
theorem exists_holdsForStars_hasTurnSign [Nonempty (E.spinGenerators s)]
    (heven : IsEvenPair E.lower E.upper)
    {b : ∀ {x y : E.spinGenerators s} {i : ℤ}, RigidDisc y x i →
      Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hb : ∀ {x y i} (q : RigidDisc y x i), (∀ j, P j (b q j) ∈ SymmetricProductSpace.points y.1.1) ∧
      AreLiftedEnds P (x' x) (b q))
    -- the signs of the lines do not see the partner
    (hdisc : ∀ (x y : E.spinGenerators s) (i j : ℕ), x ≠ y → ∃ n₁ : ℕ, ∀ n₀ ≥ n₁,
      HoldsForStars F w A P ν ε δ a x' m (fun q : RigidDisc y x (j - i) => b q)
        fun {n _ _ _ _} σ η N Q r _ _ _ _ =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        (F n).action x.1.1 + i < (F n).action y.1.1 + j → (F n).action y.1.1 + j ≤ a →
          ∀ {ρ}, (Q.opposite.datum r).IsLimitLine ρ → ∀ σ₀ e e',
            N.IsCommonSign Ω n₀ σ η Q r ρ σ₀ e → N.IsCommonSign Ω n₀ σ η Q r ρ σ₀ e' →
              ∀ q : RigidDisc y x (j - i), e (b q, j) * e (x' x, i) = e' (b q, j) * e' (x' x, i))
    (hpage : ∀ x, ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, HoldsForStars F w A P ν ε δ a x' m Empty.elim
      fun {n _ _ _ _} σ η N Q r _ _ _ _ =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ {ρ}, (Q.opposite.datum r).IsLimitLine ρ → ∀ σ₀ e e',
          N.IsCommonSign Ω n₀ σ η Q r ρ σ₀ e → N.IsCommonSign Ω n₀ σ η Q r ρ σ₀ e' →
            ∀ i : ℕ, (F n).action x.1.1 + (i + 1) ≤ a →
              e (x' x, i + 1) * e (x' x, i) = e' (x' x, i + 1) * e' (x' x, i)) :
    let V := {l : E.spinGenerators s × ℕ // (F 0).action l.1.1.1 + l.2 ≤ a}
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, HoldsForStars F w A P ν ε δ a x' m
      (fun q : Σ l m : V, RigidDisc l.1.1 m.1.1 (l.1.2 - m.1.2) => b q.2.2)
      fun {n _ _ _ _} σ η N Q r G₀ G G' lab =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      ∀ {ρ κ}, (Q.opposite.datum r).IsLimitLine ρ → SliceDatum.IsPathSign ρ κ →
        ∃ (σ₀ : ℤˣ) (e₀ : EndLabel (E.genus + 1 - 1) → ℤˣ) (e : E.spinGenerators s × ℕ → ℤˣ),
          N.IsCommonSign Ω n₀ σ η Q r ρ σ₀ e₀ ∧
          -- pages
          (∀ x (k : ℕ), (F 0).action x.1.1 + (k + 1) ≤ a →
            e₀ (x' x, k + 1) * e₀ (x' x, k) = e (x, k + 1) * e (x, k)) ∧
          -- discs
          ∀ (l m : V) (q : RigidDisc l.1.1 m.1.1 (l.1.2 - m.1.2)), m.1.1 ≠ l.1.1 →
            (F 0).action m.1.1.1.1 + m.1.2 < (F 0).action l.1.1.1.1 + l.1.2 →
            Q.opposite.HasTurnSign r h (r • G₀.field) (r • (G l.1.1).field)
              (r • (G' ⟨l, m, q⟩).field) lab a ρ κ l.1
                (e₀ (b q, l.1.2) * e₀ (x' m.1.1, m.1.2) * (e l * e m) : ℤˣ) := by
  intro V
  have := AnalyticBridge.finite_generator E
  have hfin : Finite V := by
    obtain ⟨B, hB⟩ := (finite_range fun x : E.spinGenerators s => (F 0).action x.1.1).bddBelow
    obtain ⟨k, hk⟩ := exists_nat_ge (a - B)
    refine ((finite_univ.prod (finite_Iic k)).subset fun l (hl : _ ≤ a) => ⟨trivial, ?_⟩).to_subtype
    have h1 := hB ⟨l.1, rfl⟩
    dsimp only at h1
    exact Nat.cast_le.1 ((by linarith : (l.2 : ℝ) ≤ a - B).trans hk)
  have hfin' (x y : E.spinGenerators s) (n : ℤ) := hE.finite_rigidDisc x y n
  let I := Σ l m : V, RigidDisc l.1.1 m.1.1 (l.1.2 - m.1.2)
  have hfinI : Finite I := inferInstance
  have hgen (x : E.spinGenerators s) := And.intro x.1.2.2 x.1.2.1
  choose n hn using fun q : I => hD.exists_eq_add_mul (hgen q.1.1.1) hA.pos hA.isCollar
    (hx' q.1.1.1) (hb q.2.2).1
  -- the edges of the graph are discs and pages
  let D := {q : I // q.2.1.1.1 ≠ q.1.1.1 ∧
    (F 0).action q.2.1.1.1.1.1 + q.2.1.1.2 < (F 0).action q.1.1.1.1.1 + q.1.1.2}
  let R := {v : V // (F 0).action v.1.1.1.1 + (v.1.2 + 1) ≤ a}
  let next (v : R) : V := ⟨(v.1.1.1, v.1.1.2 + 1), by simpa using v.2⟩
  let l : D ⊕ R → V := Sum.elim (fun q => q.1.1) next
  let m' : D ⊕ R → V := Sum.elim (fun q => q.1.2.1) fun v => v.1
  obtain ⟨C, hC⟩ := exists_forall_exists_mul_eq_mul Sum.isLeft l m'
    (Sum.elim (fun q => n q.1) 0) fun χ hχ => by
      obtain ⟨e, he⟩ := heven.symm.exists_sign hD.isCurveFamily_lower hD.isCurveFamily_upper hw
        hA.pos hA.isCollar (κ := χ) (fun i j hij => hχ i j (by
          cases i <;> cases j <;> first | rfl | norm_num [zeroSign] at hij)) x'
      refine ⟨fun v => e v.1.1, Sum.rec (fun q => ?_) fun v => ?_⟩
      · exact (he _ _ _ (hn q.1 ▸ (hb q.1.2.2).2)).trans (mul_comm _ _)
      · simp [l, m', next, Int.units_mul_self]
  -- a bound for all lifts
  obtain ⟨C', hC'⟩ := Finite.exists_le
    fun p : I × (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) => |n p.1 p.2|
  have hn' (q : I) (j) : |n q j| ≤ max C |C'| :=
    (hC' (q, j)).trans ((le_abs_self _).trans (le_max_right _ _))
  have hturn := eventually_atTop.2 (exists_pairSigns hE hD hz hF ht hcl hshort hpos hwind hv hw hA
    hx' hLT haL hx ha hm hm1 hmc Ω (max C |C'|) (fun q : I => (q.1, n q)) hn')
  rw [show (fun q : I => b q.2.2) = fun q i => x' q.1.1.1 i + n q i * w from funext hn]
  refine eventually_atTop.1 ?_
  filter_upwards [hturn, eventually_all.2 fun p : {p : V × V // p.2.1.1 ≠ p.1.1.1} =>
    eventually_atTop.2 (hdisc _ _ p.1.2.1.2 p.1.1.1.2 p.2),
    eventually_all.2 fun x => eventually_atTop.2 (hpage x)] with n₀ hturn hdisc hpage
  refine ((hturn.and (.finite_forall fun p : {p : V × V // p.2.1.1 ≠ p.1.1.1} =>
    (hdisc p).comp (fun q => (⟨p.1.1, p.1.2, q⟩ : I)) fun q => (hn ⟨p.1.1, p.1.2, q⟩).symm)).and
      (.finite_forall fun x => (hpage x).comp Empty.elim (fun q => q.elim))).mono ?_
  rintro k _ _ _ _ σ η N Q r G₀ G G' lab ⟨⟨hK, hdisc⟩, hpage⟩
  intro h ρ κ hρ hκ
  obtain ⟨σ₀, e, f, he, hf, hft, hKb, hsym⟩ := hK hρ hκ
  have hle {t : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℤ} (ht : ∀ j, |t j| ≤ C) (j) :
      |t j| ≤ max C |C'| := (ht j).trans (le_max_left _ _)
  have h0 (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
      |(0 : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℤ) j| ≤ max C |C'| := by simp
  obtain ⟨x₀⟩ := ‹Nonempty (E.spinGenerators s)›
  let b₀ : V × (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℤ) :=
    (⟨(x₀, 0), by simpa using hx x₀⟩, 0)
  obtain ⟨e₀, he₀, hee₀⟩ := he b₀ h0
  have hx0 {e' : (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ) × ℕ → ℤˣ} {y}
      (h : ∀ v t, (∀ i, |t i| ≤ max C |C'|) →
        e' (fun i => x' v.1.1 i + t i * w, v.1.2) = e (v, t) y) (v : V) :
      e' (x' v.1.1, v.1.2) = e (v, 0) y := by simpa using h v 0 h0
  have hb0 {e' : (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ) × ℕ → ℤˣ} {y}
      (h : ∀ v t, (∀ i, |t i| ≤ max C |C'|) →
        e' (fun i => x' v.1.1 i + t i * w, v.1.2) = e (v, t) y) (q : I) :
      e' (b q.2.2, q.1.1.2) = e (q.1, n q) y := hn q ▸ h q.1 (n q) (hn' q)
  -- the signs of the edges
  obtain ⟨e₁, he₁⟩ := hC e f (fun q => e (l q, Sum.elim (fun q => n q.1) 0 q) b₀ * e (m' q, 0) b₀)
    hf (fun v v' t t' i i' hi ht ht' => hKb v v' t t' i i' hi (hle ht) (hle ht'))
    (fun v t t' ht ht' => hsym v t t' (hle ht) (hle ht')) fun q y hy => by
      obtain ⟨e', he', hee'⟩ := he y (hle hy)
      rcases q with q | v
      · have h1 := hdisc ⟨(q.1.1, q.1.2.1), q.2.1⟩ (by simpa only [hF.action_eq] using q.2.2)
          (by simpa only [hF.action_eq] using q.1.1.2) hρ _ _ _ he₀ he' q.1.2.2
        exact (congrArg₂ _ (hb0 hee₀ q.1) (hx0 hee₀ q.1.2.1)).symm.trans
          (h1.trans (congrArg₂ _ (hb0 hee' q.1) (hx0 hee' q.1.2.1)))
      · have h1 := hpage v.1.1.1 hρ _ _ _ he₀ he' v.1.1.2 (by simpa only [hF.action_eq] using v.2)
        exact (congrArg₂ _ (hx0 hee₀ (next v)) (hx0 hee₀ v.1)).symm.trans
          (h1.trans (congrArg₂ _ (hx0 hee' (next v)) (hx0 hee' v.1)))
  have h1 (v : V) := Subtype.val_injective.extend_apply e₁ 1 v
  refine ⟨σ₀, e₀, Function.extend Subtype.val e₁ 1, he₀, fun x k hk => ?_, fun l m q hne hlt => ?_⟩
  · let v : R := ⟨⟨(x, k), by linarith⟩, hk⟩
    exact (congrArg₂ _ (hx0 hee₀ (next v)) (hx0 hee₀ v.1)).trans ((mul_one _).symm.trans
      ((congrArg _ (hf _).symm).trans ((he₁ (.inr v)).trans (congrArg₂ _ (h1 _).symm (h1 _).symm))))
  · have h2 : ∀ x y z : ℤˣ, x * y = z → x * z = y := by decide
    rw [h1, h1, hb0 hee₀ ⟨l, m, q⟩, hx0 hee₀ m]
    convert hft ⟨l, m, q⟩ using 2
    exact h2 _ _ _ (he₁ (.inl ⟨⟨l, m, q⟩, hne, hlt⟩))

end SeibergWitten.HeegaardPlug

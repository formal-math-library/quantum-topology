/-
Corner values of a component of a least split are impossible.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LeastReturn
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.SheetColour

/-!
# From corner values to the exchange

A sheet beside no trace fills a component of the lift with named pieces, so over connected
coordinates every sheet of a proper summand has a trace.  Hence values at the corners that count
the points of one component of the lifted summand, vanish at the others and move with the
component give a returning colour at a trace, and in a least split there are none.

## Main results

* `LowDimensionalTopology.Tower.Carried.exists_trace_in_sheet`: every sheet has a trace.
* `LowDimensionalTopology.Tower.IsLeastAmong.false_of_corners`: **no component of a least split has corner
  values**.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower

namespace Carried

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1} {z z' : Site G x}

open scoped Classical in
/-- A returning colour is one of the whole sheet. -/
theorem IsReturning.congr {col : Quotient (N.lift hκ).cellSetoid → ZMod 2} {h : ZMod 2}
    (hR : IsReturning N hκ z col h) (hzz : sheetSetoid N hκ z z') :
    IsReturning N hκ z' col h where
  change a ha := (hR.change a ha).trans (if_congr
    ⟨Setoid.trans' _ (Setoid.symm' _ hzz), Setoid.trans' _ hzz⟩ rfl rfl)
  out a ha ho hn := hR.out a ha ho fun h' => hn (Setoid.trans' _ (Setoid.symm' _ hzz) h')
  keep t ht := hR.keep t (Setoid.trans' _ hzz (Setoid.trans' _ ht
    (sheetSetoid_translate t (Setoid.symm' _ hzz))))

/-- **A sheet of a proper summand of connected coordinates has a trace.** -/
theorem exists_trace_in_sheet (hconn : FlagSurface.IsConnected (endPerm x) (sidePerm x)
      (g.sheetPerm hx)) (hother : ∃ φ, N.piece φ = false)
    (hzr : (N.lift hκ).IsRegion z.1 z.2) (hz : Odd z.2) :
    ∃ p : Site G x, (N.lift hκ).IsTrace p.1 p.2 ∧ sheetSetoid N hκ z (traceSide p true) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have flat : ∀ {φ h}, (N.lift hκ).IsRegion φ h → sheetSetoid N hκ z (φ, h) →
      ∀ s, flagHeight ((N.lift hκ).names s) φ = h := by
    intro φ h hr hS s
    obtain ⟨i, rfl⟩ : ∃ i, h = 2 * i + 1 := (odd_iff_of_sheet hS).1 hz
    rcases Nat.lt_trichotomy (flagHeight ((N.lift hκ).names s) φ) (2 * i + 1) with hlt | e | hgt
    · obtain ⟨t, ht⟩ := hr.2
      refine absurd ?_ (hno (φ, 2 * i)
        (show (N.lift hκ).IsTrace φ (2 * i) from ⟨⟨s, by omega⟩, t, by omega⟩))
      simpa [traceSide] using hS
    · exact e
    · refine absurd ?_ (hno (φ, 2 * i + 1) ⟨hr.1, s, hgt⟩)
      simpa [traceSide] using hS
  let K : CellFlag x → Prop := fun φ => ∃ a : Site G x,
    (N.lift hκ).IsRegion a.1 a.2 ∧ sheetSetoid N hκ z a ∧ flagBelow a.1 = φ
  have hstep : ∀ {a b : Site G x}, (N.lift hκ).patchSetoid a b →
      (N.lift hκ).IsRegion a.1 a.2 → sheetSetoid N hκ z a → K (flagBelow b.1) := fun h hr hS =>
    ⟨_, ((N.lift hκ).isRegion_iff_of_patch h).1 hr, Setoid.trans' _ hS (sheet_of_patch h), rfl⟩
  have surrounds : ∀ {φ h}, (N.lift hκ).IsRegion φ h → sheetSetoid N hκ z (φ, h) →
      ∀ a b : Fin 3, Naming.Surrounds φ ((N.lift hκ).names a) ((N.lift hκ).names b) h :=
    fun hr hS a b => ⟨min_le_of_left_le (flat hr hS a).le, le_max_of_le_left (flat hr hS a).ge⟩
  have hK₀ : ∀ φ, K φ → K φ.endFlip := by
    rintro _ ⟨⟨φ, h⟩, hr, hS, rfl⟩
    exact hstep (b := (φ.endFlip, h))
      (Relation.EqvGen.rel _ _ (Or.inl ⟨surrounds hr hS 0 1, rfl⟩)) hr hS
  have hK₁ : ∀ φ, K φ → K φ.sideFlip := by
    rintro _ ⟨⟨φ, h⟩, hr, hS, rfl⟩
    have h' := hstep (b := (φ.sideFlip, sideHeight φ ((N.lift hκ).total φ) h))
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨surrounds hr hS 0 2, rfl⟩))) hr hS
    rwa [flagBelow_sideFlip] at h'
  have hK₂ : ∀ φ, K φ → K (g.sheetFlip hx φ) := by
    rintro _ ⟨⟨φ, h⟩, hr, hS, rfl⟩
    exact hstep (b := ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) φ, h))
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨surrounds hr hS 1 2, rfl⟩))) hr hS
  have hiff : ∀ {r : CellFlag x → CellFlag x}, (∀ φ, r (r φ) = φ) → (∀ φ, K φ → K (r φ)) →
      ∀ φ, K φ ↔ K (r φ) := fun hinv h φ => ⟨h φ, fun hr => hinv φ ▸ h _ hr⟩
  obtain ⟨φ₁, hφ₁⟩ := hother
  have hclosed : K (flagBelow z.1) = K φ₁ := flagSetoid_le (r := Setoid.ker K)
    (fun φ => propext (hiff (g.isFlagSurface hx).invol₀ hK₀ φ))
    (fun φ => propext (hiff (g.isFlagSurface hx).invol₁ hK₁ φ))
    (fun φ => propext (hiff (g.isFlagSurface hx).invol₂ hK₂ φ)) (hconn (flagBelow z.1) φ₁)
  obtain ⟨⟨χ, h⟩, hr, hS, rfl⟩ := hclosed.mp ⟨z, hzr, Setoid.refl' _ z, rfl⟩
  have hodd : Odd (flagHeight ((N.lift hκ).names 0) χ) :=
    (flat hr hS 0).symm ▸ (odd_iff_of_sheet hS).1 hz
  have he := (odd_stackHeight_iff _ _).1 hodd
  unfold edgeStack at he
  rw [dif_pos χ.index_lt_edgeCount, χ.flagAt_edge] at he
  exact Bool.false_ne_true (hφ₁.symm.trans he)

end Carried

namespace IsLeastAmong

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ} {C : ∀ M : ℕ, State g M → Prop}
  (hx : IsLeastAmong g κ C x) (hκ : IsEdgePlaced g κ)
  (hstable : IsRegluingStable hκ C hx.matching)
  (hcon : g.IsConnectedCoordinates x) (hG : ∀ a : G, a * a = 1 → a = 1)
  (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ.mul_partner) c →
      IsExactCocycle (liftGluing g κ hκ.mul_partner) c)
  (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
include hx hκ hstable hcon hG hexact hint

open scoped Classical in
/-- **No component of a least split has corner values.** -/
theorem false_of_corners {N : Naming g hx.matching} {z : Fin n × Fin 10 → ℕ} (hz : N.IsSummand z)
    (hzx : z ≤ x) (hz0 : z ≠ 0) (hne : z ≠ x)
    (hgz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))
    (hleast : ∀ (M : Naming g hx.matching) (w : Fin n × Fin 10 → ℕ), M.IsSummand w →
      0 < Nat.card (CellFlag w) → Nat.card (CellFlag w) < Nat.card (CellFlag x) →
        N.defect ≤ M.defect)
    (hcomm : ∀ (ψ : CellFlag (liftCoordinates G x)) (a b : G),
      Carried.wallSetoid hx.matching hκ.mul_partner ψ (translate a ψ) →
      Carried.wallSetoid hx.matching hκ.mul_partner ψ (translate b ψ) → Commute a b)
    (ψ₀ : CellFlag (liftCoordinates G z)) (u : Fin n × G → Fin 4 → ZMod 2)
    (hglue : ∀ f i, i ≠ f.2 → u ((liftGluing g κ hκ.mul_partner).partner f).1
      ((liftGluing g κ hκ.mul_partner).vertexMap f i) = u f.1 i)
    (hedge : ∀ (o : OrientedEdge (Fin n × G)) c hca hcb, u o.1.1 o.1.2.1 + u o.1.1 o.1.2.2 =
      (Nat.count (Carried.componentPlaces hκ.mul_partner hgz ψ₀ o c hca hcb)
        (edgeCount (liftCoordinates G z) o) : ZMod 2))
    (hout : ∀ (o : OrientedEdge (Fin n × G)) c hca hcb i,
      i < edgeCount (liftCoordinates G z) o →
      ¬ Carried.componentPlaces hκ.mul_partner hgz ψ₀ o c hca hcb i → u o.1.1 o.1.2.1 +
        (Nat.count (Carried.componentPlaces hκ.mul_partner hgz ψ₀ o c hca hcb) i : ZMod 2) = 0)
    (hkeep : ∀ t, Carried.wallSetoid hgz hκ.mul_partner ψ₀ (translate t ψ₀) →
      ∀ T i, u (T.1, t * T.2) i = u T i) : False := by
  obtain ⟨a, ha, -⟩ := Carried.exists_point_over (N := N) (hκ := hκ.mul_partner) hz ψ₀
  obtain ⟨col, hR⟩ := Carried.exists_isReturning_of_corners hz ha u hglue hedge hout hkeep
  have hrest : z + (x - z) = x := funext fun i => Nat.add_sub_cancel' (hzx i)
  obtain ⟨p, hp, hS⟩ := Carried.exists_trace_in_sheet
    (hcon.isConnected hx.compatible
      (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hx.matching)
    (hz.exists_piece_eq_false hrest fun e => hne (by rw [e, add_zero] at hrest; exact hrest))
    ha.2.1 ha.1
  exact hx.not_isReturning hκ hstable hcon hG hexact hint hz hzx hz0 hne hleast hcomm hp
    (hR.congr hS)

end IsLeastAmong

end LowDimensionalTopology.Tower

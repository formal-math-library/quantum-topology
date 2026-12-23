/-
A pair of discs from a regular fibre on a middle level, assembled from its steps.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# A pair of discs off a curve on a level

A level `L` cuts the manifold into the sides `A` and `A'` and carries a curve `γ`. Discs of both
sides that miss `γ` and do not separate `L` make the group of `L` off `γ` commutative when both
are killed; so after a move they cross all in one direction, and `L` off `γ` is the plane less two
orbits of centres of unit squares, modulo a lattice, the two discs being the grid. Commutativity
puts the two centres in adjacent squares, and a band round the segment between them bounds a disc
of one side that separates `L` and meets the disc of the other side in two points.

## Main definitions

* `Manifold3.SeifertIsotopy.IsCommutativeOff`: killing two curves makes a group commutative.
* `Manifold3.SeifertIsotopy.UnrolledPosition`: a curve as the level lines of an unrolled torus.
* `Manifold3.SeifertIsotopy.IsCuffBand`: the band round the curve, read at the two holes.
* `Manifold3.SeifertIsotopy.GridPosition`: two curves in the position of a grid.

## Main results

* `Manifold3.SeifertIsotopy.exists_isPair_of_steps`
-/

open Set Function Topology
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M]

/-- A homomorphism of the group of `F` kills the set `c`: it kills every loop running in `c`,
whatever the path to it. -/
def KillsCurve {F : Set M} {G : Type*} [Group G] {x : F} (ρ : FundamentalGroup F x →* G)
    (c : Set M) : Prop :=
  ∀ (y : F) (w : Path x y) (q : Path y y), (∀ t, (q t : M) ∈ c) →
    ρ (FundamentalGroup.fromPath ⟦(w.trans q).trans w.symm⟧) = 1

/-- Every homomorphism of the group of `F` that kills `c₁` and `c₂` has commutative range. -/
def IsCommutativeOff (F c₁ c₂ : Set M) : Prop :=
  ∀ (x : F) (G : Type) [Group G] (ρ : FundamentalGroup F x →* G),
    KillsCurve ρ c₁ → KillsCurve ρ c₂ → ∀ g g', ρ g * ρ g' = ρ g' * ρ g

/-- The centre of the unit square with lower left corner `a`. -/
def squareCentre (a : ℤ × ℤ) : ℝ × ℝ :=
  ((a.1 : ℝ) + 1 / 2, (a.2 : ℝ) + 1 / 2)

/-- A lattice and two squares. -/
structure GridData where
  /-- The periods. -/
  lattice : AddSubgroup (ℤ × ℤ)
  /-- The first marked square. -/
  fst : ℤ × ℤ
  /-- The second marked square. -/
  snd : ℤ × ℤ

/-- The centres of the translates of the two marked squares. -/
def GridData.holes (g : GridData) : Set (ℝ × ℝ) :=
  {z | ∃ v ∈ g.lattice, z = squareCentre (g.fst + v) ∨ z = squareCentre (g.snd + v)}

/-- The set `F`, with the curve `c` in it, is the plane less the holes modulo the periods, `c`
being the level lines of the grid; away from the holes it is compact. -/
structure UnrolledPosition (L F c : Set M) (g : GridData) (Ψ : ℝ × ℝ → M) : Prop where
  /-- The two marked squares are different modulo the periods. -/
  snd_sub_fst : g.snd - g.fst ∉ g.lattice
  /-- The map is continuous off the holes. -/
  continuousOn : ContinuousOn Ψ g.holesᶜ
  /-- The image is `F`. -/
  image_eq : Ψ '' g.holesᶜ = F
  /-- The fibres are the orbits of the periods. -/
  apply_eq_iff : ∀ z w, z ∉ g.holes → w ∉ g.holes →
    (Ψ z = Ψ w ↔ ∃ v ∈ g.lattice, w = z + ((v.1 : ℝ), (v.2 : ℝ)))
  /-- The map is open into the level. -/
  isOpen_image : ∀ U ⊆ g.holesᶜ, IsOpen U → ∃ O, IsOpen O ∧ Ψ '' U = O ∩ L
  /-- Away from the holes the image is compact. -/
  isCompact_image : ∀ r : ℝ, 0 < r →
    IsCompact (Ψ '' {z | ∀ h ∈ g.holes, r ≤ dist z h})
  /-- The curve is the level lines. -/
  preimage_level : ∀ z ∉ g.holes, (Ψ z ∈ c ↔ ∃ n : ℤ, z.2 = n)

/-- A band round `γ` in `L` whose two sides are the punctured discs round the two marked holes,
the second read with or against the turn. -/
structure IsCuffBand (L γ : Set M) (g : GridData) (Ψ : ℝ × ℝ → M) (b : Circle × ℝ → M) :
    Prop where
  /-- The band is continuous. -/
  continuousOn : ContinuousOn b {p | |p.2| < 1}
  /-- It is injective. -/
  injOn : InjOn b {p | |p.2| < 1}
  /-- It is open into the level. -/
  isOpen_image : ∀ U ⊆ {p : Circle × ℝ | |p.2| < 1}, IsOpen U → ∃ O, IsOpen O ∧ b '' U = O ∩ L
  /-- The middle is the curve. -/
  range_middle : (range fun u => b (u, 0)) = γ
  /-- The positive side is at the first hole. -/
  apply_pos : ∀ u : Circle, ∀ s ∈ Ioo (0 : ℝ) 1,
    b (u, s) = Ψ (squareCentre g.fst + (s / 4) • ((u : ℂ).re, (u : ℂ).im))
  /-- The negative side is at the second hole. -/
  apply_neg : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u : Circle, ∀ s ∈ Ioo (-1 : ℝ) 0,
    b (u, s) = Ψ (squareCentre g.snd + (-s / 4) • ((u : ℂ).re, ε * (u : ℂ).im))

/-- An unrolled position in which a second curve `c₁` is the upright lines. -/
structure GridPosition (L F c₁ c₂ : Set M) (g : GridData) (Ψ : ℝ × ℝ → M) : Prop
    extends UnrolledPosition L F c₂ g Ψ where
  /-- The second curve is the upright lines. -/
  preimage_upright : ∀ z ∉ g.holes, (Ψ z ∈ c₁ ↔ ∃ n : ℤ, z.1 = n)

/-- The data of the torus cut along one curve: periods `(2, 0)`, `(0, 1)` and two holes side by
side. -/
def cutData : GridData where
  lattice := (AddSubgroup.zmultiples 2).prod ⊤
  fst := (0, 0)
  snd := (1, 0)

/-- The marked squares are adjacent across an upright line. -/
def GridData.IsSideBySide (g : GridData) : Prop :=
  ∃ v ∈ g.lattice, g.snd + v = g.fst + (1, 0) ∨ g.fst + v = g.snd + (1, 0)

/-- The data with the two coordinates exchanged. -/
def GridData.transpose (g : GridData) : GridData where
  lattice := g.lattice.map (AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ).toAddMonoidHom
  fst := g.fst.swap
  snd := g.snd.swap

@[simp] theorem GridData.swap_mem_lattice_transpose {g : GridData} {v : ℤ × ℤ} :
    v.swap ∈ g.transpose.lattice ↔ v ∈ g.lattice := by
  constructor
  · rintro ⟨w, hw, h⟩
    have : w.swap = v.swap := h
    rwa [← Prod.swap_injective this]
  · exact fun h => ⟨v, h, rfl⟩

theorem GridData.mem_holes_transpose {g : GridData} {z : ℝ × ℝ} :
    z ∈ g.transpose.holes ↔ z.swap ∈ g.holes := by
  constructor
  · rintro ⟨v, hv, h⟩
    rw [← v.swap_swap, GridData.swap_mem_lattice_transpose] at hv
    refine ⟨_, hv, ?_⟩
    rcases h with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro ⟨v, hv, h⟩
    refine ⟨v.swap, GridData.swap_mem_lattice_transpose.2 hv, ?_⟩
    rcases h with h | h
    exacts [Or.inl (congrArg Prod.swap h), Or.inr (congrArg Prod.swap h)]

theorem GridPosition.transpose {L F c₁ c₂ : Set M} {g : GridData} {Ψ : ℝ × ℝ → M}
    (hΨ : GridPosition L F c₁ c₂ g Ψ) : GridPosition L F c₂ c₁ g.transpose (Ψ ∘ Prod.swap) := by
  have hh : g.transpose.holes = Prod.swap ⁻¹' g.holes :=
    Set.ext fun z => GridData.mem_holes_transpose
  have himg : ∀ s : Set (ℝ × ℝ), (Ψ ∘ Prod.swap) '' s = Ψ '' (Prod.swap ⁻¹' s) := fun s => by
    rw [image_comp, image_swap_eq_preimage_swap]
  refine ⟨⟨fun h => hΨ.snd_sub_fst (GridData.swap_mem_lattice_transpose.1 h), ?_, ?_,
    fun z w hz hw => ?_, fun U hU hUo => ?_, fun r hr => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · exact hΨ.continuousOn.comp continuous_swap.continuousOn fun z hz => by rwa [hh] at hz
  · rw [himg, ← hΨ.image_eq, hh]
    congr 1
  · rw [hh] at hz hw
    refine (hΨ.apply_eq_iff z.swap w.swap hz hw).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v.swap, GridData.swap_mem_lattice_transpose.2 hv, Prod.swap_injective h⟩
    · rintro ⟨v, hv, rfl⟩
      rw [← v.swap_swap, GridData.swap_mem_lattice_transpose] at hv
      exact ⟨v.swap, hv, rfl⟩
  · rw [himg]
    refine hΨ.isOpen_image _ (fun z hz hzh => hU hz ?_) (hUo.preimage continuous_swap)
    rw [hh]
    exact hzh
  · rw [himg]
    convert hΨ.isCompact_image r hr using 2
    ext z
    simp only [mem_preimage, mem_ofPred_eq, hh]
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    all_goals
      have := h x.swap hx
      simp only [Prod.dist_eq, Prod.fst_swap, Prod.snd_swap, le_max_iff] at this ⊢
      exact this.symm
  · rw [hh] at hz
    exact hΨ.preimage_upright _ hz
  · rw [hh] at hz
    exact hΨ.preimage_level _ hz

variable {L γ : Set M} {S : Set (Set M × Set M)}

/-- **The pair, assembled.** On the ordered sides of a level, listed in both orders in `S`, five
steps give a pair of discs off `γ`. -/
theorem exists_isPair_of_steps (A₀ A₁ : Set M) (hS : S = {(A₀, A₁), (A₁, A₀)})
    (hdisc : ∀ p ∈ S, ∃ m, IsSideDisc L p.1 m ∧ IsPreconnected (L \ m) ∧ Disjoint m γ)
    (hcomm : ∀ p ∈ S, ∀ m m', IsSideDisc L p.1 m → IsPreconnected (L \ m) → Disjoint m γ →
      IsSideDisc L p.2 m' → IsPreconnected (L \ m') → Disjoint m' γ →
        IsCommutativeOff (L \ γ) (m ∩ L) (m' ∩ L))
    (hgrid : ∀ p ∈ S, ∀ m m', IsSideDisc L p.1 m → IsPreconnected (L \ m) → Disjoint m γ →
      IsSideDisc L p.2 m' → IsPreconnected (L \ m') → Disjoint m' γ →
        IsCommutativeOff (L \ γ) (m ∩ L) (m' ∩ L) →
        ∃ n n', IsSideDisc L p.1 n ∧ IsPreconnected (L \ n) ∧ Disjoint n γ ∧
          IsSideDisc L p.2 n' ∧ IsPreconnected (L \ n') ∧ Disjoint n' γ ∧
          ∃ g Ψ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) g Ψ)
    (hadjacent : ∀ p ∈ S, ∀ n n', IsSideDisc L p.1 n → IsPreconnected (L \ n) → Disjoint n γ →
      IsSideDisc L p.2 n' → IsPreconnected (L \ n') → Disjoint n' γ →
        IsCommutativeOff (L \ γ) (n ∩ L) (n' ∩ L) →
        ∀ g Ψ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) g Ψ →
          g.IsSideBySide ∨ g.transpose.IsSideBySide)
    (hband : ∀ p ∈ S, ∀ n n', IsSideDisc L p.1 n → IsPreconnected (L \ n) → Disjoint n γ →
      IsSideDisc L p.2 n' → IsPreconnected (L \ n') → Disjoint n' γ →
        ∀ g Ψ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) g Ψ → g.IsSideBySide →
          ∃ D, IsSideDisc L p.2 D ∧ Disjoint D γ ∧ IsVerticalPair L n D ∧
            (n ∩ D ∩ L).ncard = 2 ∧ IsPassable L D γ) :
    ∃ D D', IsPair L A₀ A₁ D D' ∧ Disjoint (D ∪ D') γ ∧ IsPassable L D γ ∧
      IsPassable L D' γ := by
  have h0 : (A₀, A₁) ∈ S := hS ▸ mem_insert _ _
  have h1 : (A₁, A₀) ∈ S := hS ▸ mem_insert_of_mem _ rfl
  obtain ⟨m, hm, hmc, hmγ⟩ := hdisc _ h0
  obtain ⟨m', hm', hmc', hmγ'⟩ := hdisc _ h1
  obtain ⟨n, n', hn, hnc, hnγ, hn', hnc', hnγ', g, Ψ, hΨ⟩ :=
    hgrid _ h0 m m' hm hmc hmγ hm' hmc' hmγ' (hcomm _ h0 m m' hm hmc hmγ hm' hmc' hmγ')
  rcases hadjacent _ h0 n n' hn hnc hnγ hn' hnc' hnγ'
    (hcomm _ h0 n n' hn hnc hnγ hn' hnc' hnγ') g Ψ hΨ with hs | hs
  · obtain ⟨D, hD, hDγ, hv, hD2, hpass⟩ :=
      hband _ h0 n n' hn hnc hnγ hn' hnc' hnγ' g Ψ hΨ hs
    exact ⟨n, D, ⟨hn, hD, hD2, Or.inl hv⟩, disjoint_union_left.2 ⟨hnγ, hDγ⟩,
      fun h => absurd hnc h, hpass⟩
  · obtain ⟨D, hD, hDγ, hv, hD2, hpass⟩ :=
      hband _ h1 n' n hn' hnc' hnγ' hn hnc hnγ _ _ hΨ.transpose hs
    rw [inter_comm n' D] at hD2
    exact ⟨D, n', ⟨hD, hn', hD2, Or.inr hv⟩, disjoint_union_left.2 ⟨hDγ, hnγ'⟩, hpass,
      fun h => absurd hnc' h⟩

end Manifold3.SeifertIsotopy

end

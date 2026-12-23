/-
Peeling the top arc off a family of vertical arcs with all states `+`.
-/
import Canon.Lemmas.QuantumTrace.Lead.NormalParam
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# Peeling the top arc off a family of vertical arcs

The arcs of a family of vertical arcs with all states `+` (`Skein.IsPlusArcFamily`) other than
the last one, and the last one alone, are again such families.  If the band of the last arc lies
above the bands of all the others, the class of the family in the stated skein algebra is the
product of the class of the last arc and the class of the others: a change of heights moves the
last band to the positive heights and the others to the negative heights, as in a stack.

## Main results

* `Skein.IsPlusArcFamily.exists_castSucc`, `Skein.IsPlusArcFamily.exists_last`: the arcs other
  than the last one, and the last one alone, are families of vertical arcs.
* `Skein.IsPlusArcFamily.mk_eq_mk_mul_mk`, `Skein.IsPlusArcFamily.mk_eq_mul`: peeling the top
  arc.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein.IsPlusArcFamily

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {m : ℕ} {α : Fin (m + 1) → ℝ → D} {η : Fin (m + 1) → ℝ → ℝ} {r : ℝ}
  {T : StatedSurfaceTangle (𝓡∂ 2) D}

/-- The arcs of a family of vertical arcs other than the last one form a family of vertical
arcs, with the same heights and the same half-width. -/
theorem exists_castSucc (hT : IsPlusArcFamily T α η r) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) D,
      IsPlusArcFamily T' (fun j : Fin m => α j.castSucc) (fun j : Fin m => η j.castSucc) r := by
  obtain ⟨hr, h1, h2, h3, h4, h, -⟩ := hT
  exact ⟨_, hr, fun j => h1 j.castSucc, fun j => h2 j.castSucc, fun j => h3 j.castSucc,
    fun j j' t ht t' ht' e =>
      ⟨Fin.castSucc_injective m (h4 _ _ t ht t' ht' e).1, (h4 _ _ t ht t' ht' e).2⟩,
    h.reindex (e := id) Function.injective_id (Fin.castSucc_injective m), rfl⟩

/-- The last arc of a family of vertical arcs is a family of vertical arcs, with the same height
and the same half-width. -/
theorem exists_last (hT : IsPlusArcFamily T α η r) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) D,
      IsPlusArcFamily T' (fun _ : Fin 1 => α (Fin.last m)) (fun _ : Fin 1 => η (Fin.last m))
        r := by
  obtain ⟨hr, h1, h2, h3, h4, h, -⟩ := hT
  exact ⟨_, hr, fun _ => h1 _, fun _ => h2 _, fun _ => h3 _,
    fun j j' t ht t' ht' e => ⟨Subsingleton.elim j j', (h4 _ _ t ht t' ht' e).2⟩,
    h.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => Fin.last m)
      fun j j' _ => Subsingleton.elim j j', rfl⟩

variable (o : Manifold.Orientation (𝓡∂ 2) D) (R : Type*) [CommRing R] (r₀ : Rˣ)

/-- **Peeling the top arc**, for given families over the last arc and over the others.  If the
band of the last arc of a family of vertical arcs with all states `+` lies above the bands of
all the other arcs, the class of the family in the stated skein algebra is the product of the
class of the last arc and the class of the others (the first factor of a product is above). -/
theorem mk_eq_mk_mul_mk (hT : IsPlusArcFamily T α η r) {T₁ T₂ : StatedSurfaceTangle (𝓡∂ 2) D}
    (hT₁ : IsPlusArcFamily T₁ (fun _ : Fin 1 => α (Fin.last m))
      (fun _ : Fin 1 => η (Fin.last m)) r)
    (hT₂ : IsPlusArcFamily T₂ (fun j : Fin m => α j.castSucc) (fun j : Fin m => η j.castSucc) r)
    (htop : ∀ j : Fin m, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j.castSucc τ + r < η (Fin.last m) τ' - r) :
    StatedSkein.mk o R r₀ T = StatedSkein.mk o R r₀ T₁ * StatedSkein.mk o R r₀ T₂ := by
  obtain ⟨hr, -, -, hη, -, h, rfl⟩ := hT
  obtain ⟨-, -, -, -, -, h₁, rfl⟩ := hT₁
  obtain ⟨-, -, -, -, -, h₂, rfl⟩ := hT₂
  have hcont : ∀ j, ContinuousOn (η j) (Icc 0 1) := fun j => (hη j).continuousOn
  -- a level under the last band and a level over the others
  obtain ⟨τ₁, hτ₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hcont (Fin.last m))
  have hmax : ∀ j : Fin m, ∃ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j.castSucc τ' ≤ η j.castSucc τ := fun j => by
    obtain ⟨τ, hτ, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (hcont j.castSucc)
    exact ⟨τ, hτ, fun τ' hτ' => isMaxOn_iff.1 h τ' hτ'⟩
  choose τ₀ hτ₀ hτ₀max using hmax
  obtain ⟨a, hab, ha⟩ : ∃ a, a < η (Fin.last m) τ₁ - r ∧
      ∀ j : Fin m, η j.castSucc (τ₀ j) + r ≤ a := by
    rcases isEmpty_or_nonempty (Fin m) with he | hne
    · exact ⟨η (Fin.last m) τ₁ - r - 1, by linarith, fun j => (he.false j).elim⟩
    · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
        (fun j : Fin m => η j.castSucc (τ₀ j) + r) Finset.univ_nonempty
      exact ⟨_, htop j₀ _ (hτ₀ j₀) τ₁ hτ₁, fun j => hj₀ j (Finset.mem_univ j)⟩
  obtain ⟨ψ, hψ, hdψ, hψdown, hψup⟩ := Height.exists_contDiff_down_up hab
  -- the heights of the points of the last band and of the other bands
  have hhigh : ∀ p ∈ arcBandSet (fun _ : Fin 1 => verticalBand (α (Fin.last m))
      (η (Fin.last m)) r), η (Fin.last m) τ₁ - r ≤ p.2 := by
    intro p hp
    obtain ⟨-, q, hq, rfl⟩ := mem_iUnion.1 hp
    have h1 : η (Fin.last m) τ₁ ≤ η (Fin.last m) q.1 := isMinOn_iff.1 hmin q.1 hq.1
    have h2 : -r ≤ r * q.2 := by nlinarith [hq.2.1]
    change η (Fin.last m) τ₁ - r ≤ η (Fin.last m) q.1 + r * q.2
    linarith
  have hlow : ∀ p ∈ arcBandSet (fun j : Fin m => verticalBand (α j.castSucc) (η j.castSucc) r),
      p.2 ≤ a := by
    intro p hp
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    have h1 : η j.castSucc q.1 ≤ η j.castSucc (τ₀ j) := hτ₀max j q.1 hq.1
    have h2 : r * q.2 ≤ r := by nlinarith [hq.2.2]
    change η j.castSucc q.1 + r * q.2 ≤ a
    linarith [ha j]
  have hup : ∀ A' ⊆ arcBandSet (fun _ : Fin 1 => verticalBand (α (Fin.last m))
      (η (Fin.last m)) r),
      Prod.map (id : D → D) ψ '' A' = Prod.map (id : D → D) Height.up '' A' := fun A' hA' =>
    image_congr fun p hp => Prod.ext rfl (hψup p.2 (hhigh p (hA' hp)))
  have hdown : ∀ A' ⊆ arcBandSet (fun j : Fin m => verticalBand (α j.castSucc)
      (η j.castSucc) r),
      Prod.map (id : D → D) ψ '' A' = Prod.map (id : D → D) Height.down '' A' := fun A' hA' =>
    image_congr fun p hp => Prod.ext rfl (hψdown p.2 (hlow p (hA' hp)))
  have key : (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).IsotopicB
      ((StatedTangle.ofParam h₁ fun _ _ => (1 : ℤˣ)).stack
        (StatedTangle.ofParam h₂ fun _ _ => (1 : ℤˣ))) := by
    refine StatedTangle.isotopicB_of_heightChange hψ hdψ (Prod.ext ?_ (funext fun l => ?_))
    · change Prod.map id Height.up '' bandSystemSet _ _ ∪
        Prod.map id Height.down '' bandSystemSet _ _ = Prod.map id ψ '' bandSystemSet _ _
      rw [bandSystemSet_elim0, bandSystemSet_elim0, bandSystemSet_elim0,
        arcBandSet_succ (fun j => verticalBand (α j) (η j) r), image_union, hup _ subset_rfl,
        hdown _ subset_rfl]
    · change Prod.map id Height.up '' bandEnds _ (fun _ _ => (1 : ℤˣ)) l ∪
        Prod.map id Height.down '' bandEnds _ (fun _ _ => (1 : ℤˣ)) l =
          Prod.map id ψ '' bandEnds _ (fun _ _ => (1 : ℤˣ)) l
      rw [bandEnds_succ (fun j => verticalBand (α j) (η j) r), image_union,
        hup _ (bandEnds_subset_arcBandSet _ _ l), hdown _ (bandEnds_subset_arcBandSet _ _ l)]
  rw [StatedSkein.mk_mul_mk]
  exact StatedSkein.mk_eq_of_isotopic key

/-- **Peeling the top arc.**  If the band of the last arc of a family of vertical arcs with all
states `+` lies above the bands of all the others, the class of the family in the stated skein
algebra is the product of the class of the last arc alone and the class of the others (the first
factor of a product is above). -/
theorem mk_eq_mul (hT : IsPlusArcFamily T α η r)
    (htop : ∀ j : Fin m, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      η j.castSucc τ + r < η (Fin.last m) τ' - r) :
    ∃ T₁ T₂ : StatedSurfaceTangle (𝓡∂ 2) D,
      IsPlusArcFamily T₁ (fun _ : Fin 1 => α (Fin.last m)) (fun _ => η (Fin.last m)) r ∧
      IsPlusArcFamily T₂ (fun j : Fin m => α j.castSucc) (fun j => η j.castSucc) r ∧
      StatedSkein.mk o R r₀ T = StatedSkein.mk o R r₀ T₁ * StatedSkein.mk o R r₀ T₂ := by
  obtain ⟨T₁, hT₁⟩ := hT.exists_last
  obtain ⟨T₂, hT₂⟩ := hT.exists_castSucc
  exact ⟨T₁, T₂, hT₁, hT₂, hT.mk_eq_mk_mul_mk o R r₀ hT₁ hT₂ htop⟩

end Skein.IsPlusArcFamily

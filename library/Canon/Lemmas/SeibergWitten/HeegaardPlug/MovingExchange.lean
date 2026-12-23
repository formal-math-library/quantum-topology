/-
The exchange of two copies of the plug moves with the matrix which mixes the cores.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingMatrices

/-!
# Exchanges in the plug for moving matrices

The complex structure which exchanges two copies of the plug is continuous in the matrix that mixes
the cores of the handles, and so is its commutator with the equations.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_continuous_isExchange`: **moving matrices.**
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {V V' : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The exchange does not see the relation between the cores. -/
private theorem exists_exchange_eq {D D' : SliceDatum} {Z : StripSize g}
    {B : Bool → Matrix (Fin g) (Fin g) ℝ} {E : ExchangeSide D.Slice g}
    {E' : ExchangeSide D'.Slice g} (h : ExchangeSide.AreSides D D' Z B E E')
    (r : Bool → Fin g → Fin g → Prop) :
    ∃ h' : ExchangeSide.AreSides D D' Z B { E with mixed := r } { E' with mixed := r },
      h'.exchange = h.exchange :=
  ⟨⟨h.1, h.2, h.3, h.4, ⟨h.5.1, h.5.2, h.5.3, h.5.4⟩, ⟨h.6.1, h.6.2, h.6.3, h.6.4⟩, h.7⟩, rfl⟩

/-- **The exchange of two copies of the plug moves with the matrix** which mixes the cores. -/
theorem AlignedField.exists_continuous_isExchange {N : AlignedField F A H P ν ε δ μ B}
    {s : FineScale w d} {Z : StripSize g} {G G' : ExactField o} {Q : DataPath M V}
    {Q' : DataPath M V'} {z : V} {z' : V'}
    {β : (Q.datum z).ZeroTerm} {β' : (Q'.datum z').ZeroTerm} {W : Type*} [TopologicalSpace W]
    {m : W → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} (hm : Continuous m)
    (h : ∀ v, ∃ J C, N.IsExchange s Z G G' (m v) β β' J C) :
    ∃ J C : W → _, Continuous J ∧ Continuous C ∧
      ∀ v, N.IsExchange s Z G G' (m v) β β' (J v) (C v) := by
  choose J C h hJ hC using h
  choose h1 h2 using fun v => exists_exchange_eq (h v) fun _ _ _ => True
  have h3 (v : W) : J v = (h1 v).exchange := (hJ v).trans (h2 v).symm
  have h4 := ExchangeSide.exists_isCopiesStructure_of_continuous (β := β) (β' := β')
    (B := fun v e i j => m v (edgeHandle i e) (edgeHandle j e))
    (E := { N.exchangeSide s 0 (-1) G 0 0 with mixed := fun _ _ _ => True })
    (E' := { N.exchangeSide s 0 1 G' 0 0 with mixed := fun _ _ _ => True })
    (by fun_prop) h1 fun v => ⟨C v, h3 v ▸ hC v⟩
  obtain ⟨h5, C', hC', h6⟩ := h4
  exact ⟨J, C', h5.congr fun v => (h3 v).symm, hC', fun v => ⟨h v, hJ v, (h3 v).symm ▸ h6 v⟩⟩

end SeibergWitten.HeegaardPlug

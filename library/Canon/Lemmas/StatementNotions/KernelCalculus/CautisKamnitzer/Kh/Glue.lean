/-
Khovanov's cube from functors and maps on the layers of the states.
-/
import Canon.Lemmas.Diagram.StepEdges
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.StateEdges

/-!
# Khovanov's cube from the layers of the states

Functors and dots on layers give each state a graded space, maps between the two resolutions of a
crossing give maps along the edges.  If such maps keep the shift, commute with the dots and kill
only what the sum of two dots next to the crossing kills, or reach all that it reaches, the spaces
have bases of labellings in the quantum degrees, the maps commute with the markings and none of
them is zero.

## Main definitions

* `KernelCalculus.CautisKamnitzer.StateLayers.IsLayerEdges`

## Main results

* `KernelCalculus.CautisKamnitzer.StateLayers.exists_marking_of_layerEdges`
-/

open CategoryTheory

namespace KernelCalculus.CautisKamnitzer.StateLayers

open _root_.CautisKamnitzer _root_.CautisKamnitzer.StateLayers

open KernelCalculus

open Diagram Diagram.Layered Diagram.Sliced FoamCat FlatResolution

open Function (update)

open Diagram.StepFunctors (liftMap)

universe w v v' u

variable {K : Type w} [Field K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]

/-- Maps between the two resolutions of a crossing over each word that commute with the dots and
are large at the crossing on the objects of a class that the layers keep. -/
structure IsLayerEdges (F : LayerFunctors.{w, v, v'} K C) (Good : ∀ n, C n → Prop)
    (e : ∀ (B : List LayerStep) (k i : ℕ) (b : Bool),
      F.along (.inr ((b, false), i) :: B) k ⟶ F.along (.inr ((!b, true), i) :: B) k) : Prop where
  /-- The layers keep the class. -/
  good : ∀ s n Y, Good n Y → Good (afterLayer s n) ((F.step s n).obj Y)
  /-- They commute with the dots of the word over the crossing. -/
  above {B k i b t a} : IsLayerPath (.inr ((b, false), i) :: B) k → t ≤ B.length → ∀ Y,
    (e B k i b).app Y ≫ (F.dotAt (.inr ((!b, true), i) :: B) k (t, a)).app Y =
      (F.dotAt (.inr ((b, false), i) :: B) k (t, a)).app Y ≫ (e B k i b).app Y
  /-- They keep the shift. -/
  shift {B k i b} : IsLayerPath (.inr ((b, false), i) :: B) k → ∀ Y,
    (e B k i b).app ((F.shift k).obj Y) ≫ (F.alongShift (.inr ((!b, true), i) :: B) k).hom.app Y =
      (F.alongShift (.inr ((b, false), i) :: B) k).hom.app Y ≫ (e B k i b).app Y
  /-- They kill only what a sum of dots next to the crossing kills or reach all that it
  reaches. -/
  large {B k i b} : IsLayerPath (.inr ((b, false), i) :: B) k →
    ∃ p q : ℕ × ℕ, (p.1 = B.length ∨ p.1 = B.length + 1) ∧ p.2 < i + 2 ∧
      (q.1 = B.length ∨ q.1 = B.length + 1) ∧ q.2 < i + 2 ∧
      ((∀ Y, Good k Y → LinearMap.ker ((e B k i b).app Y).hom ≤ LinearMap.ker
          (F.dotEnd (.inr ((b, false), i) :: B) Y p + F.dotEnd (.inr ((b, false), i) :: B) Y q)) ∨
        ∀ Y, Good k Y → LinearMap.range
          (F.dotEnd (.inr ((!b, true), i) :: B) Y p + F.dotEnd (.inr ((!b, true), i) :: B) Y q) ≤
            LinearMap.range ((e B k i b).app Y).hom)

variable {F : LayerFunctors.{w, v, v'} K C} {Good : ∀ n, C n → Prop} {D : TangleDiagram [] []}

/-- A lifted edge commutes with the ends and is large at two of them. -/
theorem IsLayerEdges.liftMap_endDot
    {e : ∀ (B : List LayerStep) (k i : ℕ) (b : Bool),
      F.along (.inr ((b, false), i) :: B) k ⟶ F.along (.inr ((!b, true), i) :: B) k}
    (he : IsLayerEdges F Good e) {σ τ : ℕ → Bool} {A B : List LayerStep} {k i : ℕ} {b : Bool}
    (hW : stateWord D.1 σ = A ++ .inr ((b, false), i) :: B)
    (hW' : stateWord D.1 τ = A ++ .inr ((!b, true), i) :: B) (hA : lastRow afterLayer A 0 = k)
    (X : C 0) (hX : Good 0 X) :
    (∀ g, IsEnd D.toSliced g → ∀ v,
      liftMap (e B k i b) A hW hW' hA X (endDot F D σ X (linePoint g) v) =
        endDot F D τ X (linePoint g) (liftMap (e B k i b) A hW hW' hA X v)) ∧
      ∃ g g', IsEnd D.toSliced g ∧ IsEnd D.toSliced g' ∧
        (LinearMap.ker (liftMap (e B k i b) A hW hW' hA X) ≤
            LinearMap.ker (endDot F D σ X (linePoint g) + endDot F D σ X (linePoint g')) ∨
          LinearMap.range (endDot F D τ X (linePoint g) + endDot F D τ X (linePoint g')) ≤
            LinearMap.range (liftMap (e B k i b) A hW hW' hA X)) := by
  have hpath : IsLayerPath (stateWord D.1 σ) 0 := by
    simpa using isLayerPath_stateWord σ D.2 [] rfl
  rw [hW] at hpath
  have hsB : IsLayerPath (.inr ((b, false), i) :: B) k := hA ▸ isLayerPath_drop hpath
  have hlen : D.1.length = (A ++ .inr ((b, false), i) :: B).length := by
    rw [← hW, length_stateWord]
  obtain ⟨⟨t, a⟩, ⟨t', a'⟩, ht, ha, ht', ha', hlarge⟩ := he.large hsB
  obtain ⟨g, hg, hgp⟩ := exists_end_next_to_crossing hW hA ht ha
  obtain ⟨g', hg', hgq⟩ := exists_end_next_to_crossing hW hA ht' ha'
  unfold endDot
  generalize D.1.length = m at hlen hgp hgq ⊢
  generalize hw : stateWord D.1 σ = W at hW ⊢
  generalize hw' : stateWord D.1 τ = W' at hW' ⊢
  subst hW hW'
  rw [StepFunctors.liftMap_self]
  refine ⟨fun g _ v => StepFunctors.liftNat_dotEnd (fun t a h Y => he.above hsB h Y)
    (fun Y => he.shift hsB Y) A 0 hA X _ (hlen ▸ Nat.sub_le _ _) v, g, g', hg, hg', ?_⟩
  rw [hgp, hgq]
  have hp : t ≤ B.length + 1 := by omega
  have hq : t' ≤ B.length + 1 := by omega
  exact hlarge.imp (fun h => StepFunctors.ker_liftNat_le (p := (t, a)) (q := (t', a')) hp hq he.good
    h A 0 hA X hX) fun h => StepFunctors.range_le_range_liftNat (p := (t, a)) (q := (t', a')) hp hq
    he.good h A 0 hA X hX

/-- **The markings of Khovanov's cube from the layers.**  Maps that are multiples by units of lifted
edges commute with markings in the quantum degrees and are not zero. -/
theorem exists_marking_of_layerEdges [CharZero K] {Base : C 0 → Prop} (hc : F.IsCompatible)
    (hM : F.HasModels Base) (hR : HasRelations F Base) {X : C 0} (hX : F.IsModel Base 0 X)
    (P : ∀ st : (toPD D.toSliced).State, ℤ → Submodule K (stateSpace F D X st))
    (hP : ∀ st, iSupIndep (P st)) (htop : ∀ st, iSup (P st) = ⊤)
    (hfin : ∀ st q, Module.Finite K (P st q))
    (hrank : ∀ st q, Module.finrank K (P st q) = Fintype.card {ℓ : (toPD D.toSliced).Circle st →
      Bool // (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = q})
    (hdeg : ∀ st g, IsEnd D.toSliced g → ∀ q, ∀ u ∈ P st q,
      endDot F D (stateBit st) X (linePoint g) u ∈ P st (q - 2))
    (hdim : ∀ st : (toPD D.toSliced).State, Module.finrank K (stateSpace F D X st) =
      2 ^ Fintype.card ((toPD D.toSliced).Circle st))
    {e : ∀ (B : List LayerStep) (k i : ℕ) (b : Bool),
      F.along (.inr ((b, false), i) :: B) k ⟶ F.along (.inr ((!b, true), i) :: B) k}
    (he : IsLayerEdges F Good e) (hgood : Good 0 X)
    (d : ∀ st st', stateSpace F D X st →ₗ[K] stateSpace F D X st')
    (hd : ∀ st c, st c = false → ∃ (A B : List LayerStep) (k i : ℕ) (b : Bool)
      (hW : stateWord D.1 (stateBit st) = A ++ .inr ((b, false), i) :: B)
      (hW' : stateWord D.1 (stateBit (update st c true)) = A ++ .inr ((!b, true), i) :: B)
      (hA : lastRow afterLayer A 0 = k) (r : Kˣ),
      d st (update st c true) = (r : K) • liftMap (e B k i b) A hW hW' hA X) :
    ∃ (y : ∀ st, (toPD D.toSliced).Edge → Module.End K (stateSpace F D X st))
      (b : ∀ st, Module.Basis ((toPD D.toSliced).Circle st → Bool) K (stateSpace F D X st)),
      (∀ st, KhovanovB.CubeCommutes.ActsByMarking ((toPD D.toSliced).circleOf st) (y st) (b st)) ∧
      (∀ st ℓ, b st ℓ ∈ P st (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree) ∧
      (∀ st c, st c = false → ∀ p v, d st (update st c true) (y st p v) =
        y (update st c true) p (d st (update st c true) v)) ∧
      ∀ st c, st c = false → d st (update st c true) ≠ 0 := by
  obtain ⟨y, b, hact, hbdeg, hcomm, hne⟩ :=
    exists_marked_cube hc hM hR hX P hP htop hfin hrank hdeg hdim
  refine ⟨y, b, hact, hbdeg, fun st c hst p v => ?_, fun st c hst => ?_⟩
  · obtain ⟨A, B, k, i, b', hW, hW', hA, r, hr⟩ := hd st c hst
    rw [hr, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      hcomm st _ _ (he.liftMap_endDot hW hW' hA X hgood).1 p v]
  · obtain ⟨A, B, k, i, b', hW, hW', hA, r, hr⟩ := hd st c hst
    obtain ⟨g, g', hg, hg', h⟩ := (he.liftMap_endDot hW hW' hA X hgood).2
    rw [hr]
    exact smul_ne_zero r.ne_zero (hne st _ _ g g' hg hg' h)

end KernelCalculus.CautisKamnitzer.StateLayers

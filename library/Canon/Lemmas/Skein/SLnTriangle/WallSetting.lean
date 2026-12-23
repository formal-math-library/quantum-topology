/-
Webs and morphisms at the consecutive ends of a banded move at the wall.
-/
import Canon.Lemmas.SLnSkein.FlipVertex
import Canon.Lemmas.Skein.SLnTriangle.MovePush
import Canon.Lemmas.Skein.SLnTriangle.WallMorphism

/-!
# The ends of a banded move

The webs of a banded move at the wall are stated by all states at the ends in the half-ball and by
fixed states outside, a morphism at these ends passes to their images, and the morphisms of a
strand word of one direction are read on the word of these ends.

## Main results

* `Skein.SLnTriangle.exists_restate_local`: restating inside.
* `Skein.SLnTriangle.eq_sum_of_bandedWallMove`: morphisms at the ends of a banded move.
* `Skein.SLnTriangle.exists_endWord_genPow`, `Skein.SLnTriangle.exists_castMorphism`: morphisms
  of a power of a strand on a word of ends.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat Skein.WebPicture

noncomputable section

universe w

namespace SLnSkein.VectorCat.IsFlippable

variable {R : Type*} [CommRing R] {n : ℕ} {v : Rˣ}

/-- Multiples of flippable morphisms are flippable. -/
theorem smul {u w : Word Bool} {f : (⟨u⟩ : VectorCat R n v) ⟶ ⟨w⟩} (hf : IsFlippable f) (c : R) :
    IsFlippable (c • f) := by
  obtain ⟨f', h₁, h₂, h₃⟩ := hf
  refine ⟨c • f', ?_, ?_, ?_⟩
  · unfold IsTranspose at *
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.smul_comp, h₁]
  · unfold IsTranspose at *
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.smul_comp, h₂]
  · show c • mat f' = flipMat (c • mat f)
    rw [h₃]
    rfl

end SLnSkein.VectorCat.IsFlippable

namespace Skein.SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}
  {P P₀ P₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}

/-- **The ends in a set take all states.** -/
theorem exists_restate_local {D : Set (EuclideanHalfSpace 2 × ℝ)}
    {u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hl : ListsEndsIn P D u)
    {Out : Fin n → Set (EuclideanHalfSpace 2 × ℝ)} (hOut : ∀ k, P.states k \ D = Out k)
    (p : ((vectorBraiding (R := R) n v).val (u.map Prod.snd)).ι) :
    ∃ W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n, W.frames = P.frames ∧
      W.vertices = P.vertices ∧ ∀ k, W.states k = Out k ∪ endStates u p k := by
  obtain ⟨L, hL⟩ := exists_isEndWord isPreconnected_boundary_halfPlane P
  obtain ⟨j₀, hj₀⟩ := hL.exists_states_eq (R := R) (v := v)
  obtain ⟨hu, huD, nC, nE, c, e, hp, hf, hiff⟩ := hl
  obtain ⟨hLs, nC', nE', c', e', hp', hf', hL'⟩ := hL
  have hend : ∀ q d, (q, d) ∈ u.leaves → (q, d) ∈ L.leaves := fun q d h => by
    obtain ⟨hb, x, rfl, rfl⟩ := (hiff q (huD _ h) d).1 h
    obtain ⟨x', hx', hd⟩ := exists_endFrame_eq hp hp' (hf.symm.trans hf') hb
    exact (hL' _ _).2 ⟨hb, x', hx', by rw [hd]⟩
  have hend' : ∀ q d, q ∈ D → (q, d) ∈ L.leaves → (q, d) ∈ u.leaves := fun q d hq h => by
    obtain ⟨hb, x, rfl, rfl⟩ := (hL' q d).1 h
    obtain ⟨x', hx', hd⟩ := exists_endFrame_eq hp' hp (hf'.symm.trans hf) hb
    exact (hiff _ hq _).2 ⟨hb, x', hx', by rw [hd]⟩
  have hin : ∀ {q k}, q ∈ endStates (R := R) (v := v) (n := n) u p k → q ∈ D := fun h => by
    obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates u p h
    exact huD _ hd
  obtain ⟨j, hj⟩ := exists_endStates_eq (R := R) (v := v) (fun k => Out k ∪ endStates u p k)
    (fun {k k' q} h h' => by
      rcases h with h | h <;> rcases h' with h' | h'
      · rw [← hOut, hj₀] at h h'
        exact endStates_disjoint L hLs j₀ h.1 h'.1
      · exact absurd (hin h') (by rw [← hOut] at h; exact h.2)
      · exact absurd (hin h) (by rw [← hOut] at h'; exact h'.2)
      · exact endStates_disjoint u hu p h h') L fun x hx => by
      by_cases hxD : x.1 ∈ D
      · obtain ⟨k, hk⟩ := exists_mem_endStates u p (hend' x.1 x.2 hxD hx)
        exact ⟨k, Or.inr hk⟩
      · obtain ⟨k, hk⟩ := exists_mem_endStates L j₀ hx
        exact ⟨k, Or.inl (by rw [← hOut, hj₀]; exact ⟨hk, hxD⟩)⟩
  obtain ⟨W, h₁, h₂, h₃⟩ :=
    (show IsEndWord P L from ⟨hLs, nC', nE', c', e', hp', hf', hL'⟩).exists_restate
      (R := R) (v := v) j
  refine ⟨W, h₁, h₂, fun k => ?_⟩
  rw [h₃, hj]
  refine Set.ext fun q => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases h with h | h
  · rw [← hOut, hj₀] at h
    exact exists_mem_leaves_of_mem_endStates L j₀ h.1
  · obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates u p h
    exact ⟨d, hend _ _ hd⟩

/-- **A morphism at the ends of a banded move passes to the images.** -/
theorem eq_sum_of_bandedWallMove (hε : IsEvaluation ε)
    {ψ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {f : ℝ → ℝ} {t₀ : ℝ}
    (hψ : IsOrientedHalfDisc halfPlaneOrientation ψ) (hf : IsHeightChange f)
    (hag : FramedWeb.AgreeOutside (Prod.map ψ f '' standardHalfBall) P₀ P₁)
    (hno₀ : NoEndBetween (𝓡∂ 2) (P₀.carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)})
    (hno₁ : NoEndBetween (𝓡∂ 2) (P₁.carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)})
    (hband : ∀ z ∈ standardHalfDisc, z.1 0 = 0 → bandValue ((ψ z).1 1) = bandValue t₀)
    (hheight : ∀ s, |f s - bandValue t₀| < Real.pi / 2)
    (hb₀ : IsBanded P₀) (hb₁ : IsBanded P₁)
    {u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (hl₀ : ListsEndsIn P₀ (Prod.map ψ f '' standardHalfBall) u₀)
    (hl₁ : ListsEndsIn P₁ (Prod.map ψ f '' standardHalfBall) u₁)
    {m₀ m₁ : ℕ} {d₀ : Fin m₀ → Bool} {d₁ : Fin m₁ → Bool} (hu₀ : u₀.leaves = wallEnds ψ f d₀)
    (hu₁ : u₁.leaves = wallEnds ψ f d₁)
    (g : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩) (hg : IsFlippable g)
    (heT : IsEquivariant v (fun x => T !x) (mat g))
    (heT' : IsEquivariant v (fun x => T' !x) (mat g))
    (hrel : IsLocalRelation ε (Prod.map ψ f '' standardHalfBall) P₀ P₁ g) :
    IsLocalImage ε T T' (Prod.map ψ f '' standardHalfBall) P₀ P₁ g := by
  have hin : ∀ {m : ℕ} {d : Fin m → Bool} {u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)},
      u.leaves = wallEnds ψ f d →
      ∀ x ∈ u.leaves, x.1.2 ∈ Icc (f (-1)) (f 1) ∧ bandValue (x.1.1.1 1) = bandValue t₀ := by
    intro m d u hu x hx
    rw [hu] at hx
    refine ⟨height_mem_of_mem_wallEnds hf hx, ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hband _ (wallPoint_mem_standardHalfBall i).1 (by simp [coe_halfPoint])
  have hout : ∀ {P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n},
      NoEndBetween (𝓡∂ 2) (P.carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
        {(ψ 0, f (-1))} {(ψ 0, f 1)} →
      ∀ p ∈ P.carrier \ Prod.map ψ f '' standardHalfBall,
        p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) → p.2 ∉ Icc (f (-1)) (f 1) :=
    fun h p hp hpb => h p hp hpb (connectedComponentIn_eq
      (isPreconnected_boundary_halfPlane.subset_connectedComponentIn hpb subset_rfl
        ((hψ.2.2.2 0).2 rfl))) _ rfl _ rfl
  exact IsTriangleImage.eq_sum_of_local hε (isClosed_image_standardHalfBall hψ hf) hag hb₀ hb₁
    hl₀ hl₁ (hin hu₀) (hin hu₁) (hout hno₀) (hout hno₁)
    (by linarith [(abs_lt.1 (hheight (-1))).2]) (by linarith [(abs_lt.1 (hheight 1)).1])
    g hg heT heT' hrel

variable (R v n) in
/-- The states on equal words. -/
def stateCast {U U' : Word Bool} (h : U = U') :
    ((vectorBraiding (R := R) n v).val U).ι ≃ ((vectorBraiding (R := R) n v).val U').ι :=
  Equiv.cast (congrArg (fun w => ((vectorBraiding (R := R) n v).val w).ι) h)

/-- The states of the first strand and of the rest. -/
theorem stateCast_tensor {l r r' : Word Bool} (h : r = r')
    (p : ((vectorBraiding (R := R) n v).val (.tensor l r)).ι) :
    stateCast n R v (congrArg (Word.tensor l) h) p = (p.1, stateCast n R v h p.2) := by
  subst h
  rfl

/-- A word of ends of one direction and the states on it. -/
theorem exists_endWord_genPow (b : Bool) : ∀ {m : ℕ} (e : Fin m → EuclideanHalfSpace 2 × ℝ),
    ∃ (u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (h : u.map Prod.snd = genPow b m),
      u.leaves = (List.ofFn fun i => (e i, b)) ∧
      ∀ p k, endStates (R := R) (n := n) (v := v) u p k =
        {q | ∃ i, powStates (R := R) v b m (stateCast n R v h p) i = k ∧ q = e i}
  | 0, e => ⟨.unit, rfl, rfl, fun _ k => by
      refine (Set.eq_empty_iff_forall_notMem.2 fun q => ?_).symm
      rintro ⟨i, -⟩
      exact i.elim0⟩
  | m + 1, e => by
    obtain ⟨u, h, hl, hs⟩ := exists_endWord_genPow b fun i => e i.succ
    refine ⟨.tensor (.gen (e 0, b)) u, congrArg (Word.tensor (.gen b)) h, ?_, fun p k => ?_⟩
    · simp [Word.leaves, hl, List.ofFn_succ]
    · refine Eq.trans ?_ (congrArg
        (fun p' : ((vectorBraiding (R := R) n v).val (genPow b (m + 1))).ι =>
        {q | ∃ i, powStates (R := R) v b (m + 1) p' i = k ∧ q = e i})
        (stateCast_tensor (l := Word.gen b) h p).symm)
      show {q | q = e 0 ∧ k = p.1} ∪ endStates u p.2 k = _
      rw [hs]
      ext q
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨i.succ, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        induction i using Fin.cases with
        | zero => exact Or.inl ⟨rfl, hi.symm⟩
        | succ i => exact Or.inr ⟨i, hi, rfl⟩

/-- A morphism carried along an equality of words. -/
theorem exists_castMorphism {U U' : Word Bool} (h : U = U')
    (g : (⟨U'⟩ : VectorCat R n v) ⟶ ⟨.unit⟩) :
    ∃ g' : (⟨U⟩ : VectorCat R n v) ⟶ ⟨.unit⟩, (IsFlippable g → IsFlippable g') ∧
      (∀ T : Bool → Fin n → Fin n → B,
        IsEquivariant v T (mat g) → IsEquivariant v T (mat g')) ∧
      ∀ p, mat g' p PUnit.unit = mat g (stateCast n R v h p) PUnit.unit := by
  subst h
  exact ⟨g, id, fun _ => id, fun _ => rfl⟩

end Skein.SLnTriangle

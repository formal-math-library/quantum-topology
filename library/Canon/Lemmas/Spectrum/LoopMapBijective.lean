/-
The loop isomorphism of equivariant stable homotopy groups.
-/
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

/-!
# The loop map is bijective

A pairing `Y ∧ S¹ → X` of `G`-prespectra is a loop pairing when its adjoints identify every level
of `Y` with the based loops in the level of `X`.  Then a map into a level of `Y` is the same as a
map into the level of `X` with one more circle coordinate, based at infinity in it, and this
correspondence respects based equivariant homotopies and stabilisation.  Hence the loop map
`π_n(Y) → π_{n+1}(X)` of Schwede, *Global homotopy theory*, (3.1.28), is bijective.

## Main results

* `CoordinateFree.GPrespectrum.Pairing.unloop`: the lift of a map along a loop pairing.
* `CoordinateFree.GPrespectrum.Pairing.IsLoop.classMap_bijective`: the map of classes of a loop
  pairing is bijective.
* `CoordinateFree.GPrespectrum.loopMap_bijective`: the loop map is bijective.
-/

universe w u v v'

open CategoryTheory OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {X : GPrespectrum.{w, u, v} 𝒰}
  {Y : GPrespectrum.{w, u, v'} 𝒰} {H : Subgroup G} {T : 𝒰.indexingSet}

namespace Pairing

variable {K : Type*} [TopologicalSpace K] {k₀ : K} {b : G → K → K} {P : Y.Pairing X k₀ b}

/-- At a loop pairing a point of a level of `Y` is determined by its loop. -/
theorem IsLoop.ext (hP : P.IsLoop) {W : 𝒰.indexingSet} {y y' : Y.space W}
    (h : ∀ s, P.map W (y, s) = P.map W (y', s)) : y = y' :=
  (hP W).bijective.injective (Subtype.ext (ContinuousMap.ext h))

/-- The lift to a level of `Y` of a map on `Z × K` that is based at `k₀`: the point over `z` is
the one whose loop is the restriction to `{z} × K`. -/
def unloop (hP : P.IsLoop) {W : 𝒰.indexingSet} {Z : Type*} [TopologicalSpace Z]
    (F : C(Z × K, X.space W)) (hF : ∀ z, F (z, k₀) = X.base W) : C(Z, Y.space W) :=
  ⟨fun z => ((hP W).homeomorph _).symm ⟨F.curry z, hF z⟩,
    ((hP W).homeomorph _).symm.continuous.comp (F.curry.continuous.subtype_mk _)⟩

/-- The loop of the lift is the map that was lifted. -/
theorem map_unloop (hP : P.IsLoop) {W : 𝒰.indexingSet} {Z : Type*} [TopologicalSpace Z]
    (F : C(Z × K, X.space W)) (hF : ∀ z, F (z, k₀) = X.base W) (z : Z) (s : K) :
    P.map W (unloop hP F hF z, s) = F (z, s) :=
  DFunLike.congr_fun
    (congrArg Subtype.val (((hP W).homeomorph _).apply_symm_apply ⟨F.curry z, hF z⟩)) s

end Pairing

/-- Appending a circle coordinate last is continuous. -/
theorem continuous_snoc_coordinate (n : ℕ) :
    Continuous fun p : (Fin n → OnePoint ℝ) × OnePoint ℝ =>
      (Fin.snoc p.1 p.2 : Fin (n + 1) → OnePoint ℝ) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using continuous_snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_fst

variable {n : ℕ} {P : Y.Pairing X (∞ : OnePoint ℝ) fun _ s => s}

/-- A representative of degree `n + 1` in `X` with its last circle coordinate split off. -/
def splitLast {W : 𝒰.indexingSet}
    (g : X.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W) :
    C((OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ)) × OnePoint ℝ, X.space W) :=
  g.toFun.comp ⟨fun x => (x.1.1, Fin.snoc x.1.2 x.2), continuous_fst.fst.prodMk
    ((continuous_snoc_coordinate n).comp (continuous_fst.snd.prodMk continuous_snd))⟩

/-- Splitting off the last circle coordinate sends infinity to the base point. -/
theorem splitLast_infty {W : 𝒰.indexingSet}
    (g : X.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (x : OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ)) : splitLast g (x, ∞) = X.base W :=
  g.map_base _ _ ⟨Fin.last n, Fin.snoc_last _ _⟩

/-- The representative in `Y` whose loop is a given representative in `X`. -/
def unloopRep (hP : P.IsLoop) {W : 𝒰.indexingSet}
    (g : X.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W) :
    Y.StableRep H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W where
  le := g.le
  toFun := Pairing.unloop hP (splitLast g) (splitLast_infty g)
  map_infty y := hP.ext fun s => by
    rw [Pairing.map_unloop, P.map_base]
    exact g.map_infty _
  map_base p y := by
    rintro ⟨j, hj⟩
    refine hP.ext fun s => ?_
    rw [Pairing.map_unloop, P.map_base]
    exact g.map_base _ _ ⟨j.castSucc, (Fin.snoc_castSucc (α := fun _ => OnePoint ℝ) s y j).trans hj⟩
  map_act k hk p q y hq := hP.ext fun s => by
    rw [Pairing.map_unloop]
    refine Eq.trans ?_ (P.map_act W k _ s).symm
    rw [Pairing.map_unloop]
    exact g.map_act k hk p q _ hq

/-- Lifting along a loop pairing respects stabilisation and homotopy. -/
theorem StableRep.Stabilizes.unloop (hP : P.IsLoop)
    {g g' : Σ W, X.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W}
    (hs : g.2.Stabilizes g'.2) : (unloopRep hP g.2).Stabilizes (unloopRep hP g'.2) := by
  obtain ⟨h, F, h0, h1, hi, hb, ha⟩ := hs
  let F₁ : C((I × (OnePoint ↥(g'.1.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ))) × OnePoint ℝ,
      X.space g'.1) :=
    F.comp ⟨fun x => (x.1.1, (x.1.2.1, Fin.snoc x.1.2.2 x.2)), continuous_fst.fst.prodMk
      (continuous_fst.snd.fst.prodMk ((continuous_snoc_coordinate n).comp
        (continuous_fst.snd.snd.prodMk continuous_snd)))⟩
  have hF₁ : ∀ z, F₁ (z, ∞) = X.base g'.1 := fun z => hb _ _ _ ⟨Fin.last n, Fin.snoc_last _ _⟩
  refine ⟨h, Pairing.unloop hP F₁ hF₁, fun x => hP.ext fun s => ?_,
    fun p y q r hpqr => hP.ext fun s => ?_, fun t y => hP.ext fun s => ?_,
    fun t p y ⟨j, hj⟩ => hP.ext fun s => ?_, fun t k hk p q y hq => hP.ext fun s => ?_⟩
  · rw [Pairing.map_unloop]
    refine Eq.trans ?_ (Pairing.map_unloop hP _ _ x s).symm
    exact h0 _
  · rw [Pairing.map_unloop, P.map_structureMap]
    refine Eq.trans (h1 p (Fin.snoc y s) q r hpqr) ?_
    exact congrArg (fun z => X.structureMap g.1 g'.1 h (z, .some r))
      (Pairing.map_unloop hP (splitLast g.2) (splitLast_infty g.2) (.some q, y) s).symm
  · rw [Pairing.map_unloop, P.map_base]
    exact hi t _
  · rw [Pairing.map_unloop, P.map_base]
    exact hb t p _ ⟨j.castSucc, (Fin.snoc_castSucc (α := fun _ => OnePoint ℝ) s y j).trans hj⟩
  · rw [Pairing.map_unloop]
    refine Eq.trans ?_ (P.map_act g'.1 k _ s).symm
    rw [Pairing.map_unloop]
    exact ha t k hk p q _ hq

/-- The map `π_n(Y) → π_{n+1}(X)` of a loop pairing is bijective: it has as inverse the map
that lifts a representative of degree `n + 1` along the pairing. -/
theorem Pairing.IsLoop.classMap_bijective (hP : P.IsLoop) (H : Subgroup G) (T : 𝒰.indexingSet)
    (n : ℕ) : Function.Bijective (P.classMap H T n (Fin.last n)) := by
  let ψ : X.homotopyGroup H T (n + 1) → Y.homotopyGroup H T n :=
    Quot.map (fun g => ⟨g.1, unloopRep hP g.2⟩) fun _ _ hs => StableRep.Stabilizes.unloop hP hs
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun c => ?_, fun c => ?_⟩
  · induction c using Quot.ind with
    | mk f =>
      refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
        (StableRep.ext (ContinuousMap.ext fun x => ?_))))
      refine hP.ext fun s => ?_
      show P.map f.1 ((unloopRep hP (P.suspRep (Fin.last n) f.2)).toFun x, s) =
        P.map f.1 (f.2.toFun x, s)
      rw [show (unloopRep hP (P.suspRep (Fin.last n) f.2)).toFun x =
        Pairing.unloop hP (splitLast (P.suspRep (Fin.last n) f.2)) (splitLast_infty _) x from rfl,
        Pairing.map_unloop]
      show P.map f.1 (f.2.toFun (x.1,
          Fin.removeNth (α := fun _ => OnePoint ℝ) (Fin.last n)
            (Fin.snoc (α := fun _ => OnePoint ℝ) x.2 s)),
        Fin.snoc (α := fun _ => OnePoint ℝ) x.2 s (Fin.last n)) = _
      rw [Fin.removeNth_last, Fin.init_snoc, Fin.snoc_last]
  · induction c using Quot.ind with
    | mk g =>
      refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
        (StableRep.ext (ContinuousMap.ext fun x => ?_))))
      show P.map g.1 ((unloopRep hP g.2).toFun (x.1, (Fin.last n).removeNth x.2),
        x.2 (Fin.last n)) = _
      refine (Pairing.map_unloop hP (splitLast g.2) (splitLast_infty g.2) _ _).trans ?_
      show g.2.toFun (x.1, Fin.snoc ((Fin.last n).removeNth x.2) (x.2 (Fin.last n))) = _
      rw [Fin.removeNth_last, Fin.snoc_init_self]

/-- The loop isomorphism `α : π_k^H(ΩX) → π_{k+1}^H(X)` is bijective. -/
theorem loopMap_bijective (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G) (T : 𝒰.indexingSet)
    (n : ℕ) : Function.Bijective (loopMap X H T n) :=
  (loopEval_isLoop X).classMap_bijective H T n

end CoordinateFree.GPrespectrum

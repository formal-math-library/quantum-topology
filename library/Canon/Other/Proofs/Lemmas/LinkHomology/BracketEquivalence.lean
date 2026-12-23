import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Homotopy equivalences of brackets

Two brackets are equivalent with shift `N` when maps of bidegrees `N` and `-N` between them are
inverse up to homotopy. With shift zero, the default, this is an equivalence relation. Equivalences
give isomorphisms of Khovanov homology in every bidegree and pass to the transposed complexes,
which is how they pass to mirror images.
-/

namespace Canon.LinkHomology

open KhovanovGenerator LinearMap

variable {R : Type*} [CommRing R] {D D' D'' : UnorientedDiagram}

variable (R) in
/-- A homotopy equivalence between the brackets of two diagrams that raises bidegrees by `N`. -/
def BracketEquivalent (D D' : UnorientedDiagram) (N : ℤ × ℤ := 0) : Prop :=
  ∃ (f : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R))
    (g : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D → R))
    (h : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R))
    (h' : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D' → R)),
    RaisesBidegree R f N ∧ RaisesBidegree R g (-N) ∧
    f ∘ₗ bracketDifferential R D 0 0 = bracketDifferential R D' 0 0 ∘ₗ f ∧
    g ∘ₗ bracketDifferential R D' 0 0 = bracketDifferential R D 0 0 ∘ₗ g ∧
    LinearMap.id - g ∘ₗ f =
      bracketDifferential R D 0 0 ∘ₗ h + h ∘ₗ bracketDifferential R D 0 0 ∧
    LinearMap.id - f ∘ₗ g =
      bracketDifferential R D' 0 0 ∘ₗ h' + h' ∘ₗ bracketDifferential R D' 0 0

namespace BracketEquivalent

/-- Inverse maps of bidegrees `N` and `-N`, the first a chain map, give an equivalence. -/
theorem of_inverse {N : ℤ × ℤ} (f : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R))
    (g : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D → R))
    (hf : RaisesBidegree R f N) (hg : RaisesBidegree R g (-N))
    (hfd : f ∘ₗ bracketDifferential R D 0 0 = bracketDifferential R D' 0 0 ∘ₗ f)
    (hgf : g ∘ₗ f = LinearMap.id) (hfg : f ∘ₗ g = LinearMap.id) :
    BracketEquivalent R D D' N := by
  refine ⟨f, g, 0, 0, hf, hg, hfd, ?_, by simp [hgf], by simp [hfg]⟩
  refine LinearMap.ext fun v => ?_
  have h := congr(g ($hfd (g v)))
  simp only [LinearMap.comp_apply, show ∀ w, g (f w) = w from fun w => congr($hgf w),
    show ∀ w, f (g w) = w from fun w => congr($hfg w)] at h
  exact h.symm

theorem symm {N : ℤ × ℤ} (h : BracketEquivalent R D D' N) :
    BracketEquivalent R D' D (-N) := by
  obtain ⟨f, g, k, k', hf, hg, hfd, hgd, hk, hk'⟩ := h
  exact ⟨g, f, k', k, hg, (neg_neg N).symm ▸ hf, hgd, hfd, hk', hk⟩

theorem trans {N N' : ℤ × ℤ} (h₁ : BracketEquivalent R D D' N)
    (h₂ : BracketEquivalent R D' D'' N') : BracketEquivalent R D D'' (N + N') := by
  obtain ⟨f₁, g₁, k₁, k₁', hf₁, hg₁, hfd₁, hgd₁, hk₁, hk₁'⟩ := h₁
  obtain ⟨f₂, g₂, k₂, k₂', hf₂, hg₂, hfd₂, hgd₂, hk₂, hk₂'⟩ := h₂
  refine ⟨f₂ ∘ₗ f₁, g₁ ∘ₗ g₂, k₁ + g₁ ∘ₗ k₂ ∘ₗ f₁, k₂' + f₂ ∘ₗ k₁' ∘ₗ g₂,
    hf₁.comp hf₂, neg_add_rev N N' ▸ hg₂.comp hg₁,
    ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_assoc, hfd₁, ← LinearMap.comp_assoc, hfd₂, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hgd₂, ← LinearMap.comp_assoc, hgd₁, LinearMap.comp_assoc]
  · refine LinearMap.ext fun v => ?_
    have e1 := congr($hk₁ v)
    have e2 := congr(g₁ ($hk₂ (f₁ v)))
    have e3 := congr($hgd₁ (k₂ (f₁ v)))
    have e4 := congr($hfd₁ v)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_sub, map_add] at e1 e2 e3 e4 ⊢
    rw [e3, ← e4] at e2
    linear_combination (norm := abel) e1 + e2
  · refine LinearMap.ext fun v => ?_
    have e1 := congr($hk₂' v)
    have e2 := congr(f₂ ($hk₁' (g₂ v)))
    have e3 := congr($hfd₂ (k₁' (g₂ v)))
    have e4 := congr($hgd₂ v)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_sub, map_add] at e1 e2 e3 e4 ⊢
    rw [e3, ← e4] at e2
    linear_combination (norm := abel) e1 + e2

/-- Equivalent brackets of planar diagrams give isomorphic Khovanov homology if the shift is the
one between their normalisations. -/
theorem nonempty_linearEquiv_of_shift {D D' : LinkDiagram} {N : ℤ × ℤ}
    (h : BracketEquivalent R D.toUnorientedDiagram D'.toUnorientedDiagram N) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hN₁ : N.1 = (D'.numNegative : ℤ) - D.numNegative)
    (hN₂ : N.2 = 2 * ((D'.numNegative : ℤ) - D.numNegative) -
      ((D'.numPositive : ℤ) - D.numPositive)) (i j : ℤ) :
    Nonempty (khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j) := by
  obtain ⟨f, g, k, k', hf, hg, hfd, hgd, hk, hk'⟩ := h
  have hC : ∀ {E : LinkDiagram} (a b : ℤ), khovanovChains R E a b =
      bracketChains R E.toUnorientedDiagram
        (a + E.numNegative, b - E.numPositive + 2 * E.numNegative) := fun a b => by
    refine congrArg (supportedChains R _) (funext fun x => propext ?_)
    simp only [homologicalDegree, quantumDegree]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega
  have map_chains : ∀ (a b : ℤ) v, v ∈ khovanovChains R D a b →
      f v ∈ khovanovChains R D' a b := fun a b v hv => by
    rw [hC] at hv ⊢
    convert hf.map_mem hv using 2
    ext <;> simp <;> omega
  have map_chains' : ∀ (a b : ℤ) v, v ∈ khovanovChains R D' a b →
      g v ∈ khovanovChains R D a b := fun a b v hv => by
    rw [hC] at hv ⊢
    convert hg.map_mem hv using 2
    ext <;> simp <;> omega
  have hfd' : ∀ v, f (khovanovDifferential R D v) = khovanovDifferential R D' (f v) :=
    fun v => congr($hfd v)
  have hgd' : ∀ v, g (khovanovDifferential R D' v) = khovanovDifferential R D (g v) :=
    fun v => congr($hgd v)
  -- a cycle of one bidegree that is a boundary is the boundary of a chain of the lower bidegree
  have hbd : ∀ {E : LinkDiagram}, E.IsPlanar → ∀ (z y : KhovanovGenerator _ → R),
      z ∈ khovanovChains R E i j → khovanovDifferential R E y = z →
      z ∈ khovanovBoundaries R E i j := by
    intro E hE z y hz hy
    refine ⟨bidegreePart (i - 1 + E.numNegative, j - E.numPositive + 2 * E.numNegative) y,
      (hC (E := E) (i - 1) j).symm ▸ bidegreePart_mem _ y, ?_⟩
    rw [khovanovDifferential] at hy ⊢
    rw [← (raisesBidegree_bracketDifferential hE).bidegreePart_apply, hy,
      bidegreePart_of_mem]
    convert (hC (E := E) i j) ▸ hz using 2
    ext <;> simp
    omega
  let F : khovanovCycles R D i j →ₗ[R] khovanovCycles R D' i j :=
    f.restrict fun v hv => ⟨map_chains i j v hv.1, by
      rw [SetLike.mem_coe, mem_ker, ← hfd', mem_ker.1 hv.2, map_zero]⟩
  let G : khovanovCycles R D' i j →ₗ[R] khovanovCycles R D i j :=
    g.restrict fun v hv => ⟨map_chains' i j v hv.1, by
      rw [SetLike.mem_coe, mem_ker, ← hgd', mem_ker.1 hv.2, map_zero]⟩
  let F' : khovanovHomology R D i j →ₗ[R] khovanovHomology R D' i j :=
    Submodule.mapQ _ _ F fun z hz => by
      obtain ⟨y, hy, he⟩ := hz
      exact ⟨f y, map_chains _ _ y hy, (hfd' y).symm.trans (congrArg f he)⟩
  let G' : khovanovHomology R D' i j →ₗ[R] khovanovHomology R D i j :=
    Submodule.mapQ _ _ G fun z hz => by
      obtain ⟨y, hy, he⟩ := hz
      exact ⟨g y, map_chains' _ _ y hy, (hgd' y).symm.trans (congrArg g he)⟩
  refine ⟨LinearEquiv.ofLinearMap F' G' ?_ ?_⟩ <;> refine Submodule.linearMap_qext _ ?_ <;>
    refine LinearMap.ext fun z => ?_
  · refine ((Submodule.Quotient.eq _).2 ?_).symm
    refine hbd hD' _ (k' z.1) (z - F (G z)).2.1 ?_
    have e := congr($hk' z.1)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at e
    rw [show bracketDifferential R D'.toUnorientedDiagram 0 0 z.1 = 0 from mem_ker.1 z.2.2,
      map_zero, add_zero] at e
    exact e.symm
  · refine ((Submodule.Quotient.eq _).2 ?_).symm
    refine hbd hD _ (k z.1) (z - G (F z)).2.1 ?_
    have e := congr($hk z.1)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at e
    rw [show bracketDifferential R D.toUnorientedDiagram 0 0 z.1 = 0 from mem_ker.1 z.2.2,
      map_zero, add_zero] at e
    exact e.symm

/-- Equivalent brackets of planar diagrams with the same numbers of signs give isomorphic
Khovanov homology. -/
theorem nonempty_linearEquiv {D D' : LinkDiagram}
    (h : BracketEquivalent R D.toUnorientedDiagram D'.toUnorientedDiagram) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hp : D'.numPositive = D.numPositive)
    (hn : D'.numNegative = D.numNegative) (i j : ℤ) :
    Nonempty (khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j) :=
  h.nonempty_linearEquiv_of_shift hD hD' (by simp [hn]) (by simp [hp, hn]) i j

end BracketEquivalent

/-- The transposed map. -/
def transposeMap (T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)) :
    (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D → R) :=
  Matrix.mulVecLin (Matrix.of fun x y => T (Pi.single x 1) y)

theorem transposeMap_single (T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R))
    (y : KhovanovGenerator D') (x : KhovanovGenerator D) :
    transposeMap T (Pi.single y 1) x = T (Pi.single x 1) y :=
  mulVecLin_single _ y x

theorem transposeMap_eq (T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)) :
    transposeMap T = Matrix.toLin' (LinearMap.toMatrix' T).transpose :=
  (Pi.basisFun R _).ext fun y => funext fun x => by
    rw [Pi.basisFun_apply]
    rw [transposeMap_single, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    simp [LinearMap.toMatrix'_apply]

theorem transposeMap_comp (T : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R))
    (U : (KhovanovGenerator D' → R) →ₗ[R] (KhovanovGenerator D'' → R)) :
    transposeMap (U ∘ₗ T) = transposeMap T ∘ₗ transposeMap U := by
  simp only [transposeMap_eq, LinearMap.toMatrix'_comp, Matrix.transpose_mul, Matrix.toLin'_mul]

theorem transposeMap_add (T U : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)) :
    transposeMap (T + U) = transposeMap T + transposeMap U := by
  simp only [transposeMap_eq, map_add, Matrix.transpose_add]

theorem transposeMap_sub (T U : (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D' → R)) :
    transposeMap (T - U) = transposeMap T - transposeMap U := by
  simp only [transposeMap_eq, map_sub, Matrix.transpose_sub]

theorem transposeMap_id :
    transposeMap (LinearMap.id : (KhovanovGenerator D → R) →ₗ[R] _) = LinearMap.id := by
  simp only [transposeMap_eq, LinearMap.toMatrix'_id, Matrix.transpose_one, Matrix.toLin'_one]

/-- Equivalent brackets have equivalent transposes, and so do brackets that are transposes of
these up to a reversal of the bidegrees. -/
theorem BracketEquivalent.of_transpose {E E' : UnorientedDiagram} {S : ℤ × ℤ}
    (h : BracketEquivalent R D E S)
    (U : (KhovanovGenerator D → R) ≃ₗ[R] (KhovanovGenerator D' → R))
    (V : (KhovanovGenerator E → R) ≃ₗ[R] (KhovanovGenerator E' → R)) (N M : ℤ × ℤ)
    (hU : ∀ p, (bracketChains R D p).map U.toLinearMap = bracketChains R D' (N - p))
    (hV : ∀ p, (bracketChains R E p).map V.toLinearMap = bracketChains R E' (M - p))
    (hUd : ∀ v, U (transposeMap (bracketDifferential R D 0 0) v) =
      bracketDifferential R D' 0 0 (U v))
    (hVd : ∀ v, V (transposeMap (bracketDifferential R E 0 0) v) =
      bracketDifferential R E' 0 0 (V v)) :
    BracketEquivalent R D' E' (M - N - S) := by
  obtain ⟨f, g, k, k', hf, hg, hfd, hgd, hk, hk'⟩ := h
  -- the transpose of a map raises bidegrees by the opposite of what the map does
  have htr : ∀ {A B : UnorientedDiagram} {s : ℤ × ℤ} (T : (KhovanovGenerator A → R) →ₗ[R]
      (KhovanovGenerator B → R)), RaisesBidegree R T s → RaisesBidegree R (transposeMap T) (-s) :=
    fun T hT y x hx => by
      rw [transposeMap_single]
      refine hT x y fun hy => hx ?_
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at hy ⊢
      omega
  have hdeg : ∀ {A A' B B' : UnorientedDiagram} {s a b : ℤ × ℤ}
      (X : (KhovanovGenerator A → R) ≃ₗ[R] (KhovanovGenerator A' → R))
      (Y : (KhovanovGenerator B → R) ≃ₗ[R] (KhovanovGenerator B' → R))
      (T : (KhovanovGenerator A → R) →ₗ[R] (KhovanovGenerator B → R)),
      (∀ p, (bracketChains R A p).map X.toLinearMap = bracketChains R A' (a - p)) →
      (∀ p, (bracketChains R B p).map Y.toLinearMap = bracketChains R B' (b - p)) →
      RaisesBidegree R T s →
      RaisesBidegree R (Y.toLinearMap ∘ₗ T ∘ₗ X.symm.toLinearMap) (b - a - s) := by
    intro A A' B B' s a b X Y T hX hY hT x
    have hx := single_mem_supportedChains (R := R) (P := fun x' : KhovanovGenerator A' =>
      x'.bracketHeight = (x.bracketHeight, x.bracketDegree).1 ∧
      x'.bracketDegree = (x.bracketHeight, x.bracketDegree).2) ⟨rfl, rfl⟩ 1
    obtain ⟨v, hv, hvx⟩ : Pi.single x 1 ∈
        (bracketChains R A (a - (x.bracketHeight, x.bracketDegree))).map X.toLinearMap := by
      rw [hX, sub_sub_cancel]
      exact hx
    have := hY _ ▸ Submodule.mem_map_of_mem (f := Y.toLinearMap) (hT.map_mem hv)
    rw [show b - (a - (x.bracketHeight, x.bracketDegree) + s) =
      (x.bracketHeight, x.bracketDegree) + (b - a - s) by abel] at this
    rw [← hvx]
    simpa using this
  refine ⟨V.toLinearMap ∘ₗ transposeMap g ∘ₗ U.symm.toLinearMap,
    U.toLinearMap ∘ₗ transposeMap f ∘ₗ V.symm.toLinearMap,
    U.toLinearMap ∘ₗ transposeMap k ∘ₗ U.symm.toLinearMap,
    V.toLinearMap ∘ₗ transposeMap k' ∘ₗ V.symm.toLinearMap,
    by simpa using hdeg U V _ hU hV (htr g hg),
    by convert hdeg V U _ hV hU (htr f hf) using 1; abel,
    ?_, ?_, ?_, ?_⟩ <;>
    refine LinearMap.ext fun w => ?_
  · obtain ⟨v, rfl⟩ := U.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← hUd,
      ← hVd]
    exact congr(V ($((transposeMap_comp _ _).symm.trans
      ((congrArg transposeMap hgd.symm).trans (transposeMap_comp _ _))) v))
  · obtain ⟨v, rfl⟩ := V.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← hUd,
      ← hVd]
    exact congr(U ($((transposeMap_comp _ _).symm.trans
      ((congrArg transposeMap hfd.symm).trans (transposeMap_comp _ _))) v))
  · obtain ⟨v, rfl⟩ := U.surjective w
    have e := congr(U ($(congrArg transposeMap hk) v))
    simp only [transposeMap_sub, transposeMap_id, transposeMap_add, transposeMap_comp,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_sub, map_add, hUd] at e
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← hUd]
    rw [e, add_comm, hUd]
  · obtain ⟨v, rfl⟩ := V.surjective w
    have e := congr(V ($(congrArg transposeMap hk') v))
    simp only [transposeMap_sub, transposeMap_id, transposeMap_add, transposeMap_comp,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_sub, map_add, hVd] at e
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← hVd]
    rw [e, add_comm, hVd]

end Canon.LinkHomology

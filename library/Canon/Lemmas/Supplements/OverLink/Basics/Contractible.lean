/-
The morphisms over the link from a cube to `ℝ^n ∖ ℝ^d`.
-/
import Canon.ChainFactorization.CollarAlgebra
import Canon.Lemmas.FurtherTheory.LinkManifold.Direction
import Canon.Lemmas.FurtherTheory.LinkManifold.Lengths
import Canon.Lemmas.Supplements.OverLink.Basics.PathSpaces
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CollarInCube
import Mathlib.Analysis.Convex.Contractible

/-!
# A map from a cube to the link is an embedding of the cube in `ℝ^n ∖ ℝ^d`

The framed embeddings of a cube in `ℝ^n ∖ ℝ^d ≅ ℝ^(d+1) × S^(n-d-1)` are its points up to homotopy,
so they are the points of the link, by the direction from `ℝ^d`.  Hence every map from the cube to
the link is the direction of an embedding, in a unique way up to homotopy.

See more: Ayala and Francis, *A factorization homology primer*, Example 8.16.

## Main results

* `Supplements.OverLink.exists_section`: the embeddings of a cube are the points of the link.
* `Supplements.OverLink.contractibleSpace_hom_collar`: the morphisms over the link from a cube to
  `ℝ^(d+1) × S^(n-d-1)` form a contractible space.
-/

open CategoryTheory Topology FactorizationHomology FactorizationHomology.CubeDeformation
open ChainFactorization FurtherTheory FurtherTheory.LinkManifold FieldTheoryResults.DefectTriple
open scoped unitInterval

noncomputable section

namespace Supplements.OverLink

variable {d n : ℕ}

/-- The framed embeddings of a cube in `ℝ^(d+1) × S^(n-d-1)`. -/
abbrev CollarCubes (h : d ≤ n) : Type := Emb1 (Sum.inl 1 : Piece n) (Sum.inr (collar h 1))

/-- The point to which an embedding takes a point of the cube. -/
def evalCollar (h : d ≤ n) : C(CollarCubes h × (Fin 1 × Cube n), (collar h 1).support) :=
  ⟨fun q => q.1.map q.2, continuous_eval.comp
    (((Emb1.continuous_map _ _).comp continuous_fst).prodMk continuous_snd)⟩

/-- The centre of an embedded cube. -/
def collarCentre (h : d ≤ n) : C(CollarCubes h, (collar h 1).support) :=
  (evalCollar h).comp ⟨fun e => (e, (0, origin)), by fun_prop⟩

/-- The cube has an embedding at every point, and it is determined by its centre up to homotopy. -/
theorem exists_ball (h : d ≤ n) : ∃ b : C((collar h 1).support, CollarCubes h),
    (∀ p, collarCentre h (b p) = p) ∧
      (ContinuousMap.id (CollarCubes h)).Homotopic (b.comp (collarCentre h)) := by
  have hW := isPlainOpen_collarWindow h 1
  let φ := FieldTheoryResults.DefectTriple.collarHomeomorph h 1
  let f : C(CollarCubes h, EmbeddingsIn (plainUnion d n 1) (markedOne d n) (collarWindow h)) := φ
  let g : C(EmbeddingsIn (plainUnion d n 1) (markedOne d n) (collarWindow h), CollarCubes h) :=
    φ.symm
  let ψ : C((collar h 1).support,
      ConfigsIn (plainUnion d n 1) (markedOne d n) (collarWindow h)) :=
    ⟨fun p => ⟨⟨fun _ => collarPoint h p, fun _ _ _ => Subsingleton.elim _ _, fun _ =>
      iff_of_false (fun hp => hW.notMem_axis _ (scaleCLM_mem_window (Collar.val_mem p)) hp.2)
        Bool.false_ne_true⟩, fun _ => scaleCLM_mem_window (Collar.val_mem p)⟩,
      ((continuous_pi fun _ => (collarPoint h).continuous).subtype_mk _).subtype_mk _⟩
  have hψ : ψ.comp (collarCentre h) = centresIn.comp f :=
    ContinuousMap.ext fun e => Subtype.ext (Subtype.ext (funext fun c => by
      obtain rfl : c = 0 := Subsingleton.elim _ _
      rfl))
  have hb : centresIn.comp (ballsIn hW) = .id (ConfigsIn (plainUnion d n 1) (markedOne d n) _) :=
    ContinuousMap.ext fun x => Subtype.ext (centres_ball _)
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_configsIn (b := markedOne d n) hW
  have hE' : E.toFun = centresIn := ContinuousMap.ext hE
  have hbc : (ContinuousMap.id _).Homotopic ((ballsIn (b := markedOne d n) hW).comp centresIn) := by
    have h₁ := E.left_inv.symm
    rw [hE'] at h₁
    have h₂ := h₁.comp (ContinuousMap.Homotopic.refl ((ballsIn (b := markedOne d n) hW).comp
      centresIn))
    rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc centresIn, hb,
      ContinuousMap.id_comp] at h₂
    exact h₁.trans h₂.symm
  refine ⟨g.comp ((ballsIn hW).comp ψ), fun p => ?_, ?_⟩
  · have h₁ := DFunLike.congr_fun hψ (φ.symm (ballsIn hW (ψ p)))
    have h₂ : ψ (collarCentre h (φ.symm (ballsIn hW (ψ p)))) = ψ p := by
      refine h₁.trans ?_
      change centresIn (φ (φ.symm _)) = _
      rw [φ.apply_symm_apply]
      exact DFunLike.congr_fun hb (ψ p)
    exact (isOpenEmbedding_collarPoint h).injective
      (congrFun (congrArg (fun x => x.1.1) h₂) (0 : Fin 1))
  · have h₁ := (ContinuousMap.Homotopic.refl g).comp (hbc.comp (ContinuousMap.Homotopic.refl f))
    rw [ContinuousMap.comp_assoc, ← hψ] at h₁
    exact (congrArg₂ ContinuousMap.Homotopic
      (ContinuousMap.ext fun e => φ.symm_apply_apply e) rfl).mp h₁

/-- The framed embeddings of a cube in `ℝ^(d+1) × S^(n-d-1)` are the points of the link up to
homotopy, by the direction of the centre. -/
theorem exists_section (h : d ≤ n) : ∃ s : C(Link d n, CollarCubes h),
    (∀ u, (collarOverLink h 1).toLink (collarCentre h (s u)) = u) ∧
      (ContinuousMap.id (CollarCubes h)).Homotopic
        (s.comp ((collarOverLink h 1).toLink.comp (collarCentre h))) := by
  obtain ⟨b, hb, hbc⟩ := exists_ball h
  let φ := FurtherTheory.Collar.collarHomeomorph h 1
  let o : Fin 1 × Cube (d + 1) := (0, origin)
  let m : C(Link d n, Collar.normalSphere d n) :=
    ⟨fun u => ⟨u.1, mem_normalSphere_iff.2 u.2⟩, continuous_subtype_val.subtype_mk _⟩
  let t : C(Link d n, (collar h 1).support) :=
    (φ.symm : C(_, _)).comp ((ContinuousMap.id _).prodMk (.const _ o) |>.comp m)
  have ht : ∀ u, (collarOverLink h 1).toLink (t u) = u := fun u =>
    Subtype.ext (congrArg (fun a => a.1.1) (φ.apply_symm_apply (m u, o)))
  have : ContractibleSpace (Cube (d + 1)) :=
    (convex_cube (d + 1)).contractibleSpace ⟨_, (origin : Cube (d + 1)).2⟩
  have ho : (ContinuousMap.id (Fin 1 × Cube (d + 1))).Homotopic (.const _ o) := by
    obtain ⟨y, hy⟩ := id_nullhomotopic (Fin 1 × Cube (d + 1))
    exact hy.trans ((ContinuousMap.homotopic_const_iff (X := Fin 1 × Cube (d + 1))).2
      (PathConnectedSpace.joined _ _))
  have hc : (ContinuousMap.id (collar h 1).support).Homotopic
      (t.comp (collarOverLink h 1).toLink) := by
    have h₁ := (ContinuousMap.Homotopic.refl (φ.symm : C(_, (collar h 1).support))).comp
      (((ContinuousMap.Homotopic.refl (ContinuousMap.id (Collar.normalSphere d n))).prodMap ho).comp
        (ContinuousMap.Homotopic.refl (φ : C((collar h 1).support, _))))
    refine (congrArg₂ ContinuousMap.Homotopic (ContinuousMap.ext fun p => ?_) rfl).mp h₁
    exact φ.symm_apply_apply p
  refine ⟨b.comp t, fun u => (congrArg _ (hb _)).trans (ht u), hbc.trans ?_⟩
  exact (ContinuousMap.Homotopic.refl b).comp
    (hc.comp (ContinuousMap.Homotopic.refl (collarCentre h)))

/-- **A map from a cube to the link is an embedding of the cube in `ℝ^n ∖ ℝ^d`:** for every such map
`v` the morphisms over the link from the cube to `ℝ^(d+1) × S^(n-d-1)` form a contractible space. -/
theorem contractibleSpace_hom_collar (h : d ≤ n) (v : C(Piece.pts (Sum.inl 1 : Piece n), Link d n)) :
    ContractibleSpace ((LinkManifold.of (Sum.inl 1) v : LinkManifold d n) ⟶ collarOverLink h 1) := by
  obtain ⟨s, hs, A⟩ := exists_section h
  let K : C(I × (Fin 1 × Cube n), Fin 1 × Cube n) :=
    ⟨fun q => (q.2.1, ⟨(q.1 : ℝ) • q.2.2.1, mem_cube_of_norm_lt (by
      rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) q.1.2.2).trans_lt
        (norm_lt_one_of_mem_cube q.2.2))⟩), by fun_prop⟩
  have : ContractibleSpace (UnitHom (.of (Sum.inl 1) v) (collarOverLink h 1)) :=
    contractibleSpace_homotopyTo (F := (collarOverLink h 1).toLink.comp (evalCollar h)) (v := v)
      (y₀ := (0, origin)) (K := K) (fun y => Prod.ext (Subsingleton.elim _ _)
        (Subtype.ext (zero_smul ℝ _))) (fun y => Prod.ext rfl (Subtype.ext (one_smul ℝ _))) hs A
  obtain ⟨H⟩ := homotopicWith_ofUnit_toUnit (.of (Sum.inl 1) v) (collarOverLink h 1)
  exact contractibleSpace_of_homotopic _ _ ⟨H.toHomotopy⟩

end Supplements.OverLink

end

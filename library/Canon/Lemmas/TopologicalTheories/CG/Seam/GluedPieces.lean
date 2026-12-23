/-
The copies and the cocycle of a glued manifold.
-/
import Canon.Lemmas.TopologicalTheories.CG.Seam.Cocycle
import Canon.Lemmas.TopologicalTheories.CG.Seam.Pieces
import Canon.Lemmas.TopologicalTheories.CG.Seam.WeightedCut

/-!
# The copies in a glued manifold

The open copies of a glued manifold are openly embedded with the reversed orientation, cocycles
of the bounding manifold and of the piece which agree on the loops of the common boundary glue,
and over the open pieces the weighted signatures of a cover add up.

## Main results

* `FarTopology.CG.mapsOrientation_openCopy`: an open copy.
* `FarTopology.CG.exists_gluedCopies_cocycle`: the glued cocycle.
* `FarTopology.CG.signatureOn_weighted_gluedCopies`: the sum over the pieces.
-/

open scoped Manifold ContDiff Pointwise
open Set Function Topology AlgebraicTopology SingularSimplex

noncomputable section

namespace FarTopology.CG

variable {W N P X : Type} [TopologicalSpace W] [TopologicalSpace N] [TopologicalSpace P]
  [TopologicalSpace X] {r : ℕ} {g : Fin r → C(N, W)} {i : C(N, P)}

/-- The open part of a copy in the glued manifold. -/
def openCopy (S : Rho.Glued (familyMap g) ((ContinuousMap.id (Fin r)).prodMap i) X) (j : Fin r) :
    C(↥(range i)ᶜ, X) :=
  (S.eB.comp (copyIncl r P j)).comp (subsetInclusion (range i)ᶜ)

/-- The range of an open copy. -/
theorem range_openCopy (S : Rho.Glued (familyMap g) ((ContinuousMap.id (Fin r)).prodMap i) X)
    (j : Fin r) : range (openCopy S j) = S.eB.comp (copyIncl r P j) '' (range i)ᶜ := by
  rw [openCopy, ContinuousMap.coe_comp, range_comp]
  exact congrArg _ Subtype.range_coe

/-- An open copy is openly embedded. -/
theorem isOpenEmbedding_openCopy
    (S : Rho.Glued (familyMap g) ((ContinuousMap.id (Fin r)).prodMap i) X) (j : Fin r) :
    IsOpenEmbedding (openCopy S j) :=
  ⟨(S.isEmbedding_eB.comp (isOpenEmbedding_copyIncl j).isEmbedding).comp IsEmbedding.subtypeVal,
    by rw [range_openCopy]; exact (compl_seamA_copies S).2.1 j⟩

/-- An open copy carries the reversed orientation. -/
theorem mapsOrientation_openCopy
    (S : Rho.Glued (familyMap g) ((ContinuousMap.id (Fin r)).prodMap i) X) (j : Fin r)
    {cW : singularChain W 4} {zP bP : singularChain P 4}
    (hbP : bP ∈ singularChainsIn P (range i) 4) {zX : singularChain X 4}
    (hzX : zX = singularChainPush 4 S.eA cW -
      singularChainPush 4 S.eB (copiesChain r zP - copiesChain r bP))
    {OP : singularChain ↥(range i)ᶜ 4 → ↥(range i)ᶜ → Prop}
    (hzPO : ∀ c w, OP c w →
      HomologousRel {(w : P)}ᶜ (singularChainPush 4 (subsetInclusion (range i)ᶜ) c) (-zP)) :
    MapsOrientation (openCopy S j) OP fun c x => HomologousRel {x}ᶜ c zX := by
  intro c w hcw
  set x := openCopy S j w
  have hx : x ∈ S.seam.Aᶜ := by
    rw [(compl_seamA_copies S).1]
    exact mem_iUnion.2 ⟨j, range_openCopy S j ▸ mem_range_self w⟩
  have hinj : Injective (S.eB.comp (copyIncl r P j)) :=
    S.isEmbedding_eB.injective.comp (Prod.mk_right_injective j)
  have h := (hzPO c w hcw).singularChainPush_compl (f := S.eB.comp (copyIncl r P j)) hinj
  rw [image_singleton, ← singularChainPush_comp] at h
  refine h.trans (HomologousRel.of_sub (HomologousRel.of_mem ?_))
  rw [hzX, map_sub, copiesChain, copiesChain, map_sum, ← Finset.sum_erase_add _ _
      (Finset.mem_univ j),
    map_sum, singularChainPush_comp, map_neg, map_neg,
    show ∀ A B C D : singularChain X 4, A - (B + D - C) - -D = A + C - B from
      fun A B C D => by abel]
  simp only [← singularChainPush_comp]
  refine sub_mem (add_mem ?_ (Submodule.sum_mem _ fun k _ => ?_))
    (Submodule.sum_mem _ fun k hk => ?_)
  · refine singularChainPush_mem_singularChainsIn_of_forall (T := {x}ᶜ) 4 S.eA
      (fun v (hv : S.eA v = x) => hx ?_) _
    rw [← hv]
    exact S.range_eA ▸ mem_range_self v
  · refine singularChainPush_mem_singularChainsIn (T := {x}ᶜ) 4 _ (fun p hp hpx => ?_) hbP
    have he : (k, p) = (j, (w : P)) := S.isEmbedding_eB.injective hpx
    exact w.2 ((show p = (w : P) from congrArg Prod.snd he) ▸ hp)
  · exact singularChainPush_mem_singularChainsIn_of_forall (T := {x}ᶜ) 4
      (S.eB.comp (copyIncl r P k)) (fun p (hp : S.eB (k, p) = S.eB (j, (w : P))) =>
      Finset.ne_of_mem_erase hk (congrArg Prod.fst (S.isEmbedding_eB.injective hp))) _

/-- **The glued cocycle of a bounding manifold and copies of a piece.** -/
theorem exists_gluedCopies_cocycle [T2Space X] [CompactSpace N] {G : Type} [AddCommGroup G]
    (S : Rho.Glued (familyMap g) ((ContinuousMap.id (Fin r)).prodMap i) X)
    {a₁ : singularCochain W G 1} (ha₁ : a₁ ∈ singularCocyclesB ℤ W G 1)
    {aP : singularCochain P G 1} (haP : aP ∈ singularCocyclesB ℤ P G 1)
    (hloop : ∀ j (x : N) (γ : Path x x),
      a₁ (singularSimplexMap 1 (g j) (ofPath γ)) = aP (singularSimplexMap 1 i (ofPath γ))) :
    ∃ aX ∈ singularCocyclesB ℤ X G 1, ∃ (κ₁ : W → G) (κ : Fin r → P → G),
      (∀ e, aX (singularSimplexMap 1 S.eA e) = a₁ e +
        (κ₁ (toMap e (stdSimplex.vertex 1)) - κ₁ (toMap e (stdSimplex.vertex 0)))) ∧
      ∀ j e, aX (singularSimplexMap 1 (S.eB.comp (copyIncl r P j)) e) = aP e +
        (κ j (toMap e (stdSimplex.vertex 1)) - κ j (toMap e (stdSimplex.vertex 0))) := by
  let pr : C(Fin r × P, P) := ⟨Prod.snd, continuous_snd⟩
  have hcop : (fun e => aP (singularSimplexMap 1 pr e)) ∈ singularCocyclesB ℤ (Fin r × P) G 1 :=
    (singularCocycleMap ℤ G 1 pr ⟨aP, haP⟩).2
  obtain ⟨aX, haX, κ₁, κ₂, hA, hB⟩ := exists_glued_cocycle S ha₁ hcop fun x γ => by
    obtain ⟨j, v⟩ := x
    have hj : ∀ t, (γ t).1 = j := fun t => by
      have h := (isPreconnected_range
        (f := fun s => (γ s).1) (continuous_fst.comp γ.continuous)).subsingleton
        (mem_range_self t) (mem_range_self 0)
      rw [show (γ t).1 = (γ 0).1 from h, γ.source]
    let γ' : Path v v := γ.map (f := Prod.snd) continuous_snd
    have h1 : singularSimplexMap 1 (familyMap g) (ofPath γ) =
        singularSimplexMap 1 (g j) (ofPath γ') := ext_toMap fun t => by
      simp only [toMap_singularSimplexMap, toMap_ofPath, ContinuousMap.comp_apply]
      show g (γ _).1 (γ _).2 = g j (γ _).2
      rw [hj]
    have h2 : singularSimplexMap 1 pr
        (singularSimplexMap 1 ((ContinuousMap.id (Fin r)).prodMap i) (ofPath γ)) =
          singularSimplexMap 1 i (ofPath γ') := ext_toMap fun t => by
      simp only [toMap_singularSimplexMap, toMap_ofPath, ContinuousMap.comp_apply]
      rfl
    rw [h1, h2]
    exact hloop j v γ'
  refine ⟨aX, haX, κ₁, fun j p => κ₂ (j, p), hA, fun j e => ?_⟩
  rw [show singularSimplexMap 1 (S.eB.comp (copyIncl r P j)) e =
    singularSimplexMap 1 S.eB (singularSimplexMap 1 (copyIncl r P j) e) from
      ext_toMap fun _ => rfl, hB]
  refine congrArg₂ (· + ·) (congrArg aP (ext_toMap fun _ => rfl)) ?_
  rfl

variable [CompactSpace N] [T2Space X]
  {G : Type} [CommGroup G] [Fintype G] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [CompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {O : singularChain Y 4 → Y → Prop}

omit [Fintype G] in
/-- **The weighted signature of a cover of a gluing with copies.** -/
theorem signatureOn_weighted_gluedCopies
    (S : Rho.Glued (familyMap g) ((ContinuousMap.id (Fin r)).prodMap i) X) (q : C(Y, X))
    (hq : IsCoveringMapOn q (range S.seam.collar)) (hqt : ∀ (a : G) y, q (a • y) = q y)
    (hO : IsOrientation O)
    (hg : ∀ a : G, MapsOrientation ((Homeomorph.smul a : Y ≃ₜ Y) : C(Y, Y)) O O) [Fintype G]
    {w : MonoidAlgebra ℚ G} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn ⊤ =
      ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn
          (classesIn (q ⁻¹' (S.eA '' (range (familyMap g))ᶜ)) 2) +
        ∑ j, ((Oriented.selfPairing hO (k := 2) rfl).weighted
          (cohomologyRep G Y 2) w).signatureOn (classesIn (q ⁻¹' range (openCopy S j)) 2) := by
  obtain ⟨he, ho, hd⟩ := compl_seamA_copies S
  rw [signatureOn_weighted_of_seam S.seam q hq hqt hO hg hu hw, compl_seamB, he, preimage_iUnion,
    signatureOn_weighted_classesIn_iUnion hO hg hw (fun j => (ho j).preimage q.continuous)
      (fun j k hjk => (hd hjk).preimage _) fun j a => smul_preimage_of_invariant hqt a _]
  simp only [range_openCopy]

end FarTopology.CG

end

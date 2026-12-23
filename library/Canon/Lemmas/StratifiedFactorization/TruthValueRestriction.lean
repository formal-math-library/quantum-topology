/-
Extending algebras on disks with values in the truth values.
-/
import Canon.Lemmas.InfinityCat.TruthValuesExtension
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.StratifiedFactorization.BasicFactor
import Canon.Lemmas.StratifiedFactorization.SurvivorLifts

/-!
# Extending algebras on disks with values in the truth values

An algebra on disks with values in truth values under disjunction is extended by being true at a
member when a disk on which it is true maps to that member.  A disk decomposes into basics, and on
one of them the algebra is true; a basic in a disjoint union lies in a summand.  So the extension
is true at a disjoint union only if it is true at a summand.  This holds for the manifolds with a
structure as well as for those over a given one.

## Main results

* `BManifold.exists_basics_of_reach`: the extension is true where a basic maps in on which the
  algebra is.
* `BManifold.reach_of_isCoCartesianEdge`: the extension is additive.
* `BManifold.isCoCartesianEdge_valuationMap_reach`: it carries disjoint unions to disjunctions.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat
open Topology.SnglrFam (famVertex IsExhaustive indexMap)
open InfinityCat.PropFam (Sends Reach valOf)

noncomputable section

namespace BManifold

/-- Survival, read in the maps of index sets. -/
theorem indexMap_ne_none {T : snglrTensorNerve _⦋2⦌}
    (hT : ∀ a k, Sends (snglrTensorNerve.proj.app _ T) 0 1 a k →
      ∃ c, Sends (snglrTensorNerve.proj.app _ T) 0 2 a c) (j : Fin (T.obj ⟨⟨0⟩⟩).card)
    (hj : indexMap T (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j ≠ none) :
    indexMap T (a := ⟨0⟩) (b := ⟨2⟩) (Fin.zero_le _) j ≠ none := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hj
  obtain ⟨c, _, hc, _, h⟩ := hT j k ⟨j.2, k.2, Fin.zero_le _, hk⟩
  exact fun h' => Option.some_ne_none _ (h.symm.trans h')

variable {B : CategoryOfBasics} [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (sHom X Y)]
  {K : SSet.{1}} [Quasicategory K] {c : K ⟶ mfldTensor B ⊤} {D : K.Subcomplex}
  {A : (D : SSet.{1}) ⟶ nerve PropFam.{1}}

/-- What an algebra on disks reaches it reaches from a family of basics: a true disk decomposes into
basics, and on one of them the algebra is true. -/
theorem exists_basics_of_reach (hc : LiftsSurvivors (c ≫ toFamilies B ⊤))
    (hD : D = InfinityCat.fullSubcomplex K (c.app (op ⦋0⦌) ⁻¹' diskFamilies B ⊤))
    (hA : A ≫ PropFam.proj = D.ι ≫ c ≫ mfldTensor.proj B ⊤)
    (hA' : ∀ e : (D : SSet.{1}) _⦋1⦌, IsExhaustive (edgeHom (c.app _ e.1).base) →
      IsCoCartesianEdge PropFam.proj (A.app _ e))
    {y : K _⦋0⦌} {j : ℕ} (h : Reach (c ≫ mfldTensor.proj B ⊤) (valOf A) y j) :
    ∃ (z : (D : SSet.{1}) _⦋0⦌) (k : K _⦋1⦌) (a : ℕ), K.δ 1 k = z.1 ∧ K.δ 0 k = y ∧
      Sends ((c ≫ mfldTensor.proj B ⊤).app _ k) 0 1 a j ∧ valOf A z a ∧
        ∀ i, ((famOf (c.app _ z.1)).mem i).space.IsBasic := by
  let q := c ≫ toFamilies B ⊤
  have hDv (x : K _⦋0⦌) : x ∈ D.obj (op ⦋0⦌) ↔ c.app _ x ∈ diskFamilies B ⊤ := by
    rw [hD]
    exact vertex_mem_fullSubcomplex_iff x
  obtain ⟨d, h, i, h₁, h₀, hs, hv⟩ := h
  obtain ⟨Z, G, hG, hG', hZ⟩ := exists_basics ((hDv d.1).1 d.2)
  let t : snglrTensorNerve _⦋1⦌ :=
    (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ G)
  have ht₀ : snglrTensorNerve.δ 0 t = famVertex (famOf (c.app _ d.1)) :=
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have ht₁ : snglrTensorNerve.δ 1 t = famVertex Z :=
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  obtain ⟨g, hg₀, hg⟩ := hc.exists_edge d.1 t (fun j => indexMap_ofNerve G ▸ hG' j)
    (ht₀.trans (base_eq_famVertex _).symm)
  have hgZ : famOf (c.app _ (K.δ 1 g)) = Z :=
    congrArg (fun b : snglrTensorNerve _⦋0⦌ => b.obj ⟨⟨0⟩⟩)
      ((SSet.δ_naturality_apply q 1 g).trans ((congrArg _ hg).trans ht₁))
  have hzD : c.app _ (K.δ 1 g) ∈ diskFamilies B ⊤ := mem_diskFamilies_of_forall (by
    rw [hgZ]
    exact fun n N hN => mem_isDisk_of_space_isBasic (hN ▸ hZ n))
  let g' : (D : SSet.{1}) _⦋1⦌ := ⟨g, hD ▸ mem_fullSubcomplex_of_edge (Edge.mk' g) hzD
    (hg₀.symm ▸ (hDv d.1).1 d.2)⟩
  have hgt : (c.app _ g).base = t := hg
  obtain ⟨a, ha, hva⟩ := (PropFam.isCoCartesianEdge_app_iff A hA g').1
    (hA' g' (hgt ▸ (edgeHom_ofNerve G).symm ▸ hG)) i
      (by rwa [show (D : SSet.{1}).δ 0 g' = d from Subtype.ext hg₀])
  obtain ⟨k, hk₁, hk₀, hk⟩ := PropFam.exists_composite (p := c ≫ mfldTensor.proj B ⊤) (e := g)
    (e' := h) (hg₀.trans h₁.symm) ha hs
  exact ⟨(D : SSet.{1}).δ 1 g', k, a, hk₁, hk₀.trans h₀, hk, hva, hgZ ▸ hZ⟩

/-- True disks mapping to a disjoint union map to a summand. -/
theorem reach_of_isCoCartesianEdge (hc : LiftsSurvivors (c ≫ toFamilies B ⊤))
    (hD : D = InfinityCat.fullSubcomplex K (c.app (op ⦋0⦌) ⁻¹' diskFamilies B ⊤))
    (hA : A ≫ PropFam.proj = D.ι ≫ c ≫ mfldTensor.proj B ⊤)
    (hA' : ∀ e : (D : SSet.{1}) _⦋1⦌, IsExhaustive (edgeHom (c.app _ e.1).base) →
      IsCoCartesianEdge PropFam.proj (A.app _ e))
    {e : K _⦋1⦌} (he : IsCoCartesianEdge (mfldTensor.proj B ⊤) (c.app _ e)) {j : ℕ}
    (h : Reach (c ≫ mfldTensor.proj B ⊤) (valOf A) (K.δ 0 e) j) :
    ∃ b, Sends ((c ≫ mfldTensor.proj B ⊤).app _ e) 0 1 b j ∧
      Reach (c ≫ mfldTensor.proj B ⊤) (valOf A) (K.δ 1 e) b := by
  let q := c ≫ toFamilies B ⊤
  let p := c ≫ mfldTensor.proj B ⊤
  obtain ⟨z, k, a, hk₁, hk₀, hk, hva, hZ⟩ := exists_basics_of_reach hc hD hA hA' h
  -- the morphism of the basics to the target factors through the source
  obtain ⟨T, hT₀, hT₁, hT⟩ := exists_triangle_of_isCoCartesianEdge he (h := q.app _ k) (by
      refine (SSet.δ_naturality_apply q 0 k).symm.trans ?_
      exact (congrArg (q.app _) hk₀).trans (SSet.δ_naturality_apply q 0 e)) (by
    rw [show (q.app _ k).obj ⟨⟨0⟩⟩ = famOf (c.app _ z.1) from
      congrArg (fun b : snglrTensorNerve _⦋0⦌ => b.obj ⟨⟨0⟩⟩)
        ((SSet.δ_naturality_apply q 1 k).symm.trans (congrArg (q.app _) hk₁))]
    exact hZ)
  obtain ⟨σ, hσ₀, hσ₁, -⟩ := hc.exists_two_simplex e k hk₀ T (indexMap_ne_none hT) hT₀ hT₁
  have hk' : Sends (p.app _ σ) 0 2 a j := by
    rwa [← PropFam.sends_δ_one, hσ₁]
  obtain ⟨b, hab, hbj⟩ := hk'.exists_between (j := 1) (Fin.zero_le _) (by decide)
  rw [← PropFam.sends_δ_two] at hab
  rw [← PropFam.sends_δ_zero, hσ₀] at hbj
  refine ⟨b, hbj, z, K.δ 2 σ, a, ?_, ?_, hab, hva⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).trans
      ((congrArg (K.δ 1) hσ₁).trans hk₁)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).trans (congrArg (K.δ 1) hσ₀)

/-- The extension of an algebra carries coCartesian edges to coCartesian ones. -/
theorem isCoCartesianEdge_valuationMap_reach (hc : LiftsSurvivors (c ≫ toFamilies B ⊤))
    (hD : D = InfinityCat.fullSubcomplex K (c.app (op ⦋0⦌) ⁻¹' diskFamilies B ⊤))
    (hA : A ≫ PropFam.proj = D.ι ≫ c ≫ mfldTensor.proj B ⊤)
    (hA' : ∀ e : (D : SSet.{1}) _⦋1⦌, IsExhaustive (edgeHom (c.app _ e.1).base) →
      IsCoCartesianEdge PropFam.proj (A.app _ e))
    {e : K _⦋1⦌} (he : IsCoCartesianEdge (mfldTensor.proj B ⊤) (c.app _ e)) :
    IsCoCartesianEdge PropFam.proj ((PropFam.valuationMap (c ≫ mfldTensor.proj B ⊤)
      (Reach (c ≫ mfldTensor.proj B ⊤) (valOf A)) PropFam.isMonotoneValuation_reach).app _ e) := by
  refine (PropFam.isCoCartesianEdge_app_iff _ rfl e).2 fun j hj => ?_
  obtain ⟨b, hb, hbr⟩ := reach_of_isCoCartesianEdge hc hD hA hA' he
    ((PropFam.valOf_valuationMap _ _ _ _).1 hj).2
  exact ⟨b, hb, (PropFam.valOf_valuationMap _ _ _ _).2 ⟨PropFam.lt_card_of_reach hbr, hbr⟩⟩

end BManifold

end

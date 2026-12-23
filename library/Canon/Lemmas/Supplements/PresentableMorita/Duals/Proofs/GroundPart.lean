import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GroundPoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FullPart

/-!
# Parts of the ground of a Segal diagram

A set of path components of edges of a Segal diagram over Segal's category that contains the
composites and the tensor products of its members gives a part of the ground calculus of the
diagram, that of the chains with total edges in the set.

## Main definitions and results

* `HigherCat.GammaFibred.IsClosedSet`: the closure conditions.
* `HigherCat.GammaFibred.IsClosedSet.isPart`: the part of the ground.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita Bridge

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}

/-- A set of path components of edges that contains the composites and the tensor products of its
members. -/
structure IsClosedSet (A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u}))
    (P : Set (SSet.π₀ (((A.obj ((1 : ℕ) : SegalGamma)) _⦋1⦌) _⦋0⦌))) : Prop where
  comp (t : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 2) :
    SSet.π₀.mk (levelMap (SimplexCategory.δ 2) t) ∈ P →
      SSet.π₀.mk (levelMap (SimplexCategory.δ 0) t) ∈ P →
        SSet.π₀.mk (levelMap (SimplexCategory.δ 1) t) ∈ P
  tensor (k : ℕ) (w : levelPoint (A.obj (k : SegalGamma)) 1) :
    (∀ β, SSet.π₀.mk (mapPoint (A.map (SegalGamma.segalMorphism k β)) w) ∈ P) →
      SSet.π₀.mk (mapPoint (A.map (SegalGamma.foldMorphism k)) w) ∈ P

/-- A property of the entries of two families holds for those of their concatenation. -/
theorem Fam.forall_append {K : Type} [Category.{0} K] {F : SegalGamma × K ⥤ Cat.{u, u}} {n : K}
    {X Y : Fam F n} (p : F.obj (((1 : ℕ) : SegalGamma), n) → Prop) (hX : ∀ a, p (X.obj a))
    (hY : ∀ a, p (Y.obj a)) (a : Fin (X.len + Y.len)) : p (Fin.append X.obj Y.obj a) := by
  induction a using Fin.addCases with
  | left a => rw [Fin.append_left]; exact hX a
  | right a => rw [Fin.append_right]; exact hY a

variable (hA : IsSegalDiagram A)
  {P : Set (SSet.π₀ (((A.obj ((1 : ℕ) : SegalGamma)) _⦋1⦌) _⦋0⦌))} (hP : IsClosedSet A P)

include hP

/-- The total edge of a chain lies in a closed set when its entries do. -/
theorem IsClosedSet.totalPoint_mem {x : (groundCalculus hA).Ob 1}
    (h : ∀ a, SSet.π₀.mk (HoPoint.point (Fam.obj x a)) ∈ P) :
    SSet.π₀.mk (totalPoint hA x) ∈ P := by
  let hS := hasSegalEquivalences_hoFunctor (isSegalDiagram_ground hA)
  let z : HoPoint ((isSegalDiagram_ground hA).row (Fam.len x : SegalGamma) (op ⦋1⦌)) :=
    (Fam.exists_lift hS x).choose
  have hx : totalPoint hA x =
      mapPoint (A.map (SegalGamma.foldMorphism (Fam.len x))) z.point := by
    change (((A.map (SegalGamma.foldMorphism (Fam.len x))).app (op ⦋1⦌) ≫
      (A.obj ((1 : ℕ) : SegalGamma)).map (𝟙 (op ⦋1⦌))).app (op ⦋0⦌)).app (op ⦋0⦌) z.point = _
    rw [(A.obj ((1 : ℕ) : SegalGamma)).map_id, Category.comp_id]
  rw [hx]
  refine hP.tensor _ _ fun β => ?_
  obtain ⟨φ⟩ : Nonempty (((hoFunctor (isSegalDiagram_ground hA)).map
      (hom₂ (SegalGamma.segalMorphism (Fam.len x) β) (𝟙 (op ⦋1⦌)))).toFunctor.obj z ⟶
        Fam.obj x β) := by
    have hb := Fam.proj_base hS x β
    generalize Fam.proj hS x β = f at hb
    obtain ⟨b, φ⟩ := f
    subst hb
    exact ⟨φ⟩
  have e := HoArrow.π₀_mk_src_eq_π₀_mk_tgt (fun a => ⟨a, rfl⟩) (HoPoint.arrow φ)
  refine (congrArg (· ∈ P) (Eq.trans ?_ e)).mpr (h β)
  change _ = SSet.π₀.mk ((((A.map (SegalGamma.segalMorphism (Fam.len x) β)).app (op ⦋1⦌) ≫
      (A.obj ((1 : ℕ) : SegalGamma)).map (𝟙 (op ⦋1⦌))).app (op ⦋0⦌)).app (op ⦋0⦌) z.point)
  rw [(A.obj ((1 : ℕ) : SegalGamma)).map_id, Category.comp_id]

/-- The total edge of a tensor product lies in a closed set when those of the factors do. -/
theorem IsClosedSet.totalPoint_ten_mem {x y : (groundCalculus hA).Ob 1}
    (hx : SSet.π₀.mk (totalPoint hA x) ∈ P) (hy : SSet.π₀.mk (totalPoint hA y) ∈ P) :
    SSet.π₀.mk (totalPoint hA ((groundCalculus hA).ten x y)) ∈ P := by
  obtain ⟨f, fs, ft⟩ := (exists_mor_ground_iff hA (groundPoint hA (totalPoint hA x)) x).2
    (π₀_totalPoint_groundPoint hA _)
  obtain ⟨g, gs, gt⟩ := (exists_mor_ground_iff hA (groundPoint hA (totalPoint hA y)) y).2
    (π₀_totalPoint_groundPoint hA _)
  have e := (exists_mor_ground_iff hA ((groundCalculus hA).ten (groundPoint hA (totalPoint hA x))
    (groundPoint hA (totalPoint hA y))) ((groundCalculus hA).ten x y)).1
      ⟨(groundCalculus hA).tenM f g, by rw [(groundCalculus hA).src_tenM, fs, gs],
        by rw [(groundCalculus hA).tgt_tenM, ft, gt]⟩
  exact e ▸ hP.totalPoint_mem hA (Fam.forall_append (X := groundPoint hA (totalPoint hA x))
    (Y := groundPoint hA (totalPoint hA y)) (fun z => SSet.π₀.mk (HoPoint.point
      (hZ := (isSegalDiagram_ground hA).row ((1 : ℕ) : SegalGamma) (op ⦋1⦌)) z) ∈ P)
    (fun _ => hx) fun _ => hy)

/-- **A closed set of edges is a part of the ground.** -/
theorem IsClosedSet.isPart : (gammaGround hA).paths.IsPart
    fun x : WeakCalculus.Family (groundCalculus hA) 1 =>
      SSet.π₀.mk (totalPoint hA (x.pt (𝟙 _))) ∈ P where
  comp (t : WeakCalculus.Family (groundCalculus hA) 2) h₁ h₂ := by
    have key : ∀ (θ θ' : ⦋1⦌ ⟶ ⦋2⦌), θ = θ' →
        SSet.π₀.mk (totalPoint hA ((t.restrict θ).pt (𝟙 _))) =
          SSet.π₀.mk (levelMap θ' (totalPoint hA (t.pt (𝟙 _)))) := by
      rintro θ _ rfl
      exact (congrArg (fun θ => SSet.π₀.mk (totalPoint hA (t.pt θ))) (Category.id_comp θ)).trans
        (π₀_totalPoint_pt hA t θ)
    have k₁ := key _ (SimplexCategory.δ 2) (by decide : vtx ![0, 1] = _)
    have k₂ := key _ (SimplexCategory.δ 0) (by decide : vtx ![1, 2] = _)
    have k₃ := key _ (SimplexCategory.δ 1) (by decide : vtx ![0, 2] = _)
    exact (congrArg (· ∈ P) k₃).mpr (hP.comp _ ((congrArg (· ∈ P) k₁).mp h₁)
      ((congrArg (· ∈ P) k₂).mp h₂))
  unit := (congrArg (fun x => SSet.π₀.mk (totalPoint hA x) ∈ P)
    ((groundCalculus hA).res_id _)).mpr (hP.totalPoint_mem hA fun a => a.elim0)
  ten hx hy := hP.totalPoint_ten_mem hA hx hy
  path {f} hf h := (congrArg (· ∈ P) ((exists_path_family_iff hA _ _).1 ⟨f, hf, rfl, rfl⟩)).mp h

end HigherCat.GammaFibred

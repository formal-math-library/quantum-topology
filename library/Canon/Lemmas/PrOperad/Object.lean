/-
The vertices of the simplicial set of locally presentable linear categories that the
categories are, and the edges between them.
-/
import Canon.PrTensor.OperadObject
import Canon.Lemmas.PrOperad.Simplices

/-!
# The objects of `PrOp k` given by the categories

* `PrOp.pt_eq_vertex`, `PrOp.family_pt`, `PrOp.pt_injective`: the object of a category is the
  vertex of the family with this one member, and distinct categories give distinct objects.
* `PrOp.proj_app_pt`, `PrOp.exists_eq_pt_of_proj_app_eq`: the objects of the categories are the
  vertices over the pointed set `⟨1⟩`.
* `PrOp.exists_edge_ofFunctor_eq`: an edge between the objects of two categories that lies
  over the degenerate edge at `⟨1⟩` is the edge of an additive, linear and cocontinuous
  functor.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp

open PrOp.Fam

/-- The object of a category is the vertex of the family with this one member. -/
theorem pt_eq_vertex (C : Pr.{w, w, w+1} k) : pt C = vertex (Fam.single C) :=
  rfl

/-- The object of a category stands for the family with this one member. -/
theorem family_pt (C : Pr.{w, w, w+1} k) : family (pt C) = Fam.single C :=
  rfl

/-- Distinct categories give distinct objects of `PrOp k`. -/
theorem pt_injective : Function.Injective (pt : Pr.{w, w, w+1} k → (PrOp.{w} k) _⦋0⦌) :=
  fun _ _ h => Fam.single_injective (vertex_injective h)

/-- The structure map sends the object of a category to the pointed set `⟨1⟩`. -/
theorem proj_app_pt (C : Pr.{w, w, w+1} k) : (proj k).app _ (pt C) = InfinityCat.NFin.pt 1 :=
  proj_app_vertex (pt C)

/-- A vertex of `PrOp k` over the pointed set `⟨1⟩` is the object of a category. -/
theorem exists_eq_pt_of_proj_app_eq (v : (PrOp.{w} k) _⦋0⦌)
    (h : (proj k).app _ v = InfinityCat.NFin.pt 1) : ∃ C : Pr.{w, w, w+1} k, v = pt C :=
  exists_eq_vertex_single_of_proj_app_eq v h

/-- The edge of an additive, linear and cocontinuous functor from `C` to `D` goes from the
object of `C` to the object of `D` and lies over the degenerate edge at the pointed set
`⟨1⟩`. -/
theorem δ_proj_app_edge_ofFunctor {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    (PrOp.{w} k).δ 1 (edge (Hom.ofFunctor F hF)) = pt C ∧
      (PrOp.{w} k).δ 0 (edge (Hom.ofFunctor F hF)) = pt D ∧
        (proj k).app (op ⦋1⦌) (edge (Hom.ofFunctor F hF)) =
          (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1) :=
  ⟨δ_one_edge _, δ_zero_edge _, (proj_app_edge _).trans ((congrArg
    (fun α => ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of.{w + 2} 1)
      (X₁ := InfinityCat.FinPtd.of 1) α)
    (funext fun i => congrArg some (Subsingleton.elim (0 : Fin 1) i))).trans
    (nerve.σ_zero_nerveEquiv_symm (InfinityCat.FinPtd.of.{w + 2} 1)).symm)⟩

/-- An edge of `PrOp k` from the object of `C` to the object of `D` that lies over the
degenerate edge at the pointed set `⟨1⟩` is the edge of an additive, linear and cocontinuous
functor from `C` to `D`. -/
theorem exists_edge_ofFunctor_eq {C D : Pr.{w, w, w+1} k} (E : (PrOp.{w} k) _⦋1⦌)
    (h₁ : (PrOp.{w} k).δ 1 E = pt C) (h₀ : (PrOp.{w} k).δ 0 E = pt D)
    (hE : (proj k).app (op ⦋1⦌) E = (InfinityCat.NFin.{w + 2}).σ 0 (InfinityCat.NFin.pt 1)) :
    ∃ (F : C.carrier ⥤ D.carrier)
      (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F),
      E = edge (Hom.ofFunctor F hF) := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), edge f = E :=
    ⟨_, _, hom E, edge_hom E⟩
  rw [δ_one_edge] at h₁
  rw [δ_zero_edge] at h₀
  obtain rfl : X = Fam.single C := vertex_injective h₁
  obtain rfl : Y = Fam.single D := vertex_injective h₀
  have hf : Hom.index f 0 = some 0 := by
    rw [proj_app_edge] at hE
    have h' : ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of.{w + 2} 1)
        (X₁ := InfinityCat.FinPtd.of 1) (Hom.index f) =
          ComposableArrows.mk₁ (𝟙 (InfinityCat.FinPtd.of.{w + 2} 1)) :=
      hE.trans (nerve.σ_zero_nerveEquiv_symm (InfinityCat.FinPtd.of.{w + 2} 1))
    have h : Hom.index f = 𝟙 (InfinityCat.FinPtd.of.{w + 2} 1) :=
      CoherentNerve.hom_eq_of_sigma_mk_eq (E := InfinityCat.FinPtd.{w + 2})
        (A := InfinityCat.FinPtd.of 1) (B := InfinityCat.FinPtd.of 1) (f := Hom.index f)
        (g := 𝟙 (InfinityCat.FinPtd.of.{w + 2} 1)) (congrArg
          (fun F : ComposableArrows InfinityCat.FinPtd.{w + 2} 1 =>
            (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
              Σ A B : InfinityCat.FinPtd.{w + 2}, A ⟶ B)) h')
    exact congrFun h 0
  exact ⟨Hom.toFunctor f, Hom.additive_linear_preservesColimits_toFunctor f hf,
    congrArg edge (Hom.ofFunctor_toFunctor f hf).symm⟩

end PrOp

end PrTensor

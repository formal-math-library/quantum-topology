/-
The value of a group class on a torus of two simplices of a free quotient.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Cohomology
import Canon.Lemmas.StableMappingClass.Classifying.SimplicialAction
import Canon.Lemmas.StableMappingClass.Recon.Euler.PushPairing

/-!
# The value of a group class on a torus

Let a classifying map of the quotient by a free action carry the class of a group cocycle `z` to
that of a cochain `Φ`.  Two triangles of the quotient forming a torus, whose corners lift to
translates of one vertex by commuting classes `w`, `u`, have `Φ`-values differing by the value of
`z` on the torus of `w` and `u`.

## Main results

* `StableMappingClass.Classifying.SimplicialAction.exists_label_eq`: the labels of translates.
* `StableMappingClass.Recon.torusValue_eq_sub`: the value.
-/

open CategoryTheory Simplicial Opposite
open StableMappingClass.Classifying
open InfinityCat (vertexOf vertexOf_app)

noncomputable section

namespace StableMappingClass

namespace Classifying.SimplicialAction

variable {E Q : SSet.{0}} {G : Type} [Group G] (A : SimplicialAction E Q G)

/-- The classifying map on a simplex with vertices translates of one vertex. -/
theorem exists_label_eq {f : Q ⟶ barSSet G} (hf : A.freeQuotient.IsClassifying f)
    (e₀ : E _⦋0⦌) :
    ∃ c₀ : G, ∀ (d : SimplexCategoryᵒᵖ) (x : E.obj d) (i j : Fin (d.unop.len + 1))
      (a b : A.sym.obj (op ⦋0⦌)), vertexOf x i = A.act _ a e₀ → vertexOf x j = A.act _ b e₀ →
        (f.app d (A.proj.app d x)).1 i j =
          c₀⁻¹ * ((A.component _ a)⁻¹ * A.component _ b) * c₀ := by
  obtain ⟨c, hc, hfc⟩ := hf
  refine ⟨c (A.toKernelOrbits.app _ e₀), fun d x i j a b hi hj => ?_⟩
  have hv : ∀ (l : Fin (d.unop.len + 1)) (a' : A.sym.obj (op ⦋0⦌)),
      vertexOf x l = A.act _ a' e₀ →
      c (vertexOf (A.toKernelOrbits.app d x) l) =
        A.component _ a' * c (A.toKernelOrbits.app _ e₀) := fun l a' hl => by
    rw [vertexOf_app, hl, ← A.actClass_mk rfl e₀]
    exact hc (A.component _ a') (A.toKernelOrbits.app _ e₀)
  refine (congrArg (fun φ => (φ.app d (A.toKernelOrbits.app d x)).1 i j) hfc).trans ?_
  show (c (vertexOf (A.toKernelOrbits.app d x) i))⁻¹ *
    c (vertexOf (A.toKernelOrbits.app d x) j) = _
  rw [hv i a hi, hv j b hj]
  group

end Classifying.SimplicialAction

namespace Recon

variable {E Q : SSet.{0}} {G : Type} [Group G] (A : SimplicialAction E Q G) {k : Type} [CommRing k]

/-- **The value of a class on a torus of two triangles.** -/
theorem torusValue_eq_sub {f : Q ⟶ barSSet G} (hf : A.freeQuotient.IsClassifying f)
    (z : groupCohomology.cocycles (Rep.trivial k G k) 2) (Φ : Classifying.cocycles k Q 2)
    (hΦ : cohomologyMap k f 2 (barClass G k 2 (groupCohomology.π _ 2 z)) = classOf Φ)
    (e₀ : E _⦋0⦌) (x₁ x₂ : E _⦋2⦌) (a b c : A.sym.obj (op ⦋0⦌))
    (h₁₀ : vertexOf x₁ (0 : Fin 3) = e₀) (h₁₁ : vertexOf x₁ (1 : Fin 3) = A.act _ a e₀)
    (h₁₂ : vertexOf x₁ (2 : Fin 3) = A.act _ c e₀) (h₂₀ : vertexOf x₂ (0 : Fin 3) = e₀)
    (h₂₁ : vertexOf x₂ (1 : Fin 3) = A.act _ b e₀)
    (h₂₂ : vertexOf x₂ (2 : Fin 3) = A.act _ c e₀)
    (hc₁ : A.component _ c = A.component _ a * A.component _ b)
    (hc₂ : A.component _ c = A.component _ b * A.component _ a)
    (hd₀ : Q.δ 0 (A.proj.app _ x₁) = Q.δ 2 (A.proj.app _ x₂))
    (hd₁ : Q.δ 1 (A.proj.app _ x₁) = Q.δ 1 (A.proj.app _ x₂))
    (hd₂ : Q.δ 2 (A.proj.app _ x₁) = Q.δ 0 (A.proj.app _ x₂)) :
    torusValue (groupCohomology.iCocycles (Rep.trivial k G k) 2 z) (A.component _ a)
        (A.component _ b) =
      Φ.1 (A.proj.app _ x₁) - Φ.1 (A.proj.app _ x₂) := by
  obtain ⟨c₀, hc₀⟩ := A.exists_label_eq hf e₀
  rw [barClass_π] at hΦ
  obtain ⟨η, hη⟩ := mem_coboundaries_succ.1
    ((classOf_eq_iff (a := cocycleMap f 2 (barCocycle 2 z)) (b := Φ)).1 hΦ)
  have e : ∀ y : Q _⦋2⦌, η (Q.δ 0 y) - η (Q.δ 1 y) + η (Q.δ 2 y) =
      groupCohomology.iCocycles (Rep.trivial k G k) 2 z (edges (f.app _ y)) - Φ.1 y := fun y => by
    refine Eq.trans ?_ (congrFun hη y)
    rw [dCochain_apply]
    erw [Fin.sum_univ_three]
    simp [sub_eq_add_neg]
  have hone : A.act _ (1 : A.sym.obj (op ⦋0⦌)) e₀ = e₀ := A.act_one _ _
  have hcomm : Commute (A.component _ a) (A.component _ b) := hc₁.symm.trans hc₂
  have l₁ : edges (f.app _ (A.proj.app _ x₁)) =
      ![c₀⁻¹ * A.component _ a * c₀, c₀⁻¹ * A.component _ b * c₀] := funext fun i => by
    fin_cases i
    · refine (hc₀ (op ⦋2⦌) x₁ (0 : Fin 3) (1 : Fin 3) 1 a (h₁₀.trans hone.symm) h₁₁).trans ?_
      simp
    · refine (hc₀ (op ⦋2⦌) x₁ (1 : Fin 3) (2 : Fin 3) a c h₁₁ h₁₂).trans ?_
      simp [hc₁]
  have l₂ : edges (f.app _ (A.proj.app _ x₂)) =
      ![c₀⁻¹ * A.component _ b * c₀, c₀⁻¹ * A.component _ a * c₀] := funext fun i => by
    fin_cases i
    · refine (hc₀ (op ⦋2⦌) x₂ (0 : Fin 3) (1 : Fin 3) 1 b (h₂₀.trans hone.symm) h₂₁).trans ?_
      simp
    · refine (hc₀ (op ⦋2⦌) x₂ (1 : Fin 3) (2 : Fin 3) b c h₂₁ h₂₂).trans ?_
      simp [hc₂]
  have e₁ := e (A.proj.app _ x₁)
  have e₂ := e (A.proj.app _ x₂)
  rw [l₁, hd₀, hd₁, hd₂] at e₁
  rw [l₂] at e₂
  have hconj := torusValue_conj (groupCohomology.TrivialCup.d_iCocycles z) c₀⁻¹ hcomm
  rw [inv_inv] at hconj
  rw [← hconj, torusValue]
  linear_combination e₂ - e₁

end Recon

end StableMappingClass

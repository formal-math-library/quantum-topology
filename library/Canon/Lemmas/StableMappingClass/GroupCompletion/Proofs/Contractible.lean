import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Tower

/-!
# The chains ending in a tower are contractible

For each degree of the second index the chains ending at one vertex contract onto that vertex, as
the nerve of a slice category does. So the diagonal of the colimit over the tower is weakly
contractible.

## Main results

* `StableMappingClass.GroupCompletion.Tower.isWeakEquivalence_diag_total`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat CobordismProgram.Descent CobordismProgram.Bisimplicial

noncomputable section

namespace StableMappingClass.GroupCompletion

/-- The vertices sent to `1` go to the last vertex. -/
def pushToLast {p : ℕ} (t : (Δ[1] : SSet.{u}) _⦋p⦌) :
    (⦋p + 1⦌ : SimplexCategory) ⟶ ⦋p + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => Fin.lastCases (Fin.last (p + 1))
        (fun j => if t j = 0 then j.castSucc else Fin.last (p + 1)) i
      monotone' := fun i j h => by
        dsimp only
        induction j using Fin.lastCases with
        | last => rw [Fin.lastCases_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
          | cast i =>
            simp only [Fin.lastCases_castSucc]
            by_cases hj : t j = 0
            · have hi : t i = 0 := le_antisymm
                (hj ▸ SSet.stdSimplex.monotone_apply t (Fin.castSucc_le_castSucc_iff.1 h))
                (Fin.zero_le _)
              simp [hi, hj, Fin.castSucc_le_castSucc_iff.1 h]
            · simp [hj, Fin.le_last] }

/-- The values on the vertices before the last. -/
theorem pushToLast_castSucc {p : ℕ} (t : (Δ[1] : SSet.{u}) _⦋p⦌) (j : Fin (p + 1)) :
    (pushToLast t).toOrderHom j.castSucc =
      if t j = 0 then j.castSucc else Fin.last (p + 1) :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (p + 2)) (last := Fin.last (p + 1))
    (cast := fun j => if t j = 0 then j.castSucc else Fin.last (p + 1)) j

/-- The last vertex is kept. -/
theorem pushToLast_last {p : ℕ} (t : (Δ[1] : SSet.{u}) _⦋p⦌) :
    (pushToLast t).toOrderHom (Fin.last (p + 1)) = Fin.last (p + 1) :=
  Fin.lastCases_last (motive := fun _ => Fin (p + 2))
    (cast := fun j => if t j = 0 then j.castSucc else Fin.last (p + 1))

/-- The last vertex is kept. -/
theorem lastVertex_pushToLast {p : ℕ} (t : (Δ[1] : SSet.{u}) _⦋p⦌) :
    lastVertex (p + 1) ≫ pushToLast t = lastVertex (p + 1) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => pushToLast_last t))

/-- Pushing to the last vertex is natural. -/
theorem extendLast_pushToLast {p q : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋p⦌)
    (t : (Δ[1] : SSet.{u}) _⦋p⦌) :
    extendLast θ ≫ pushToLast t = pushToLast ((Δ[1] : SSet.{u}).map θ.op t) ≫ extendLast θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change (pushToLast t).toOrderHom ((extendLast θ).toOrderHom i) =
    (extendLast θ).toOrderHom ((pushToLast ((Δ[1] : SSet.{u}).map θ.op t)).toOrderHom i)
  induction i using Fin.lastCases with
  | last => rw [extendLast_last, pushToLast_last, pushToLast_last, extendLast_last]
  | cast i =>
    rw [extendLast_castSucc, pushToLast_castSucc, pushToLast_castSucc]
    change _ = (extendLast θ).toOrderHom (if t (θ.toOrderHom i) = 0 then _ else _)
    split
    · exact (extendLast_castSucc θ i).symm
    · exact (extendLast_last θ).symm

namespace Tower

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (T : Tower Z) (i : ℕ) (l : SimplexCategoryᵒᵖ)

/-- The vertex of the tower as a vertex of the chains ending at it. -/
def endVertex : ((T.stage i).flip.obj l) _⦋0⦌ :=
  ⟨act Z (SimplexCategory.isTerminalZero.from ⦋1⦌) ((T.vertex i).app l (point l)), by
    change act Z (lastVertex 1) _ = _
    rw [← act_comp, SimplexCategory.isTerminalZero.hom_ext (lastVertex 1 ≫ _) (𝟙 _), act_id]⟩

/-- The deformation of the chains ending at a vertex onto it. -/
def contraction :
    SSet.Homotopy (𝟙 ((T.stage i).flip.obj l)) (SSet.const (T.endVertex i l)) where
  h :=
    { app := fun a => ↾fun z => ⟨act Z (pushToLast (p := a.unop.len) z.2) z.1.1, by
        change act Z (lastVertex (a.unop.len + 1)) _ = _
        rw [← act_comp, lastVertex_pushToLast]
        exact z.1.2⟩
      naturality := fun a a' f => by
        ext z
        refine Subtype.ext ?_
        change act Z (pushToLast ((Δ[1] : SSet.{u}).map f z.2))
            (act Z (extendLast (n := a.unop.len) (m := a'.unop.len) f.unop) z.1.1) =
          act Z (extendLast (n := a.unop.len) (m := a'.unop.len) f.unop)
            (act Z (pushToLast z.2) z.1.1)
        rw [← act_comp, ← act_comp]
        exact congrArg (act Z · z.1.1) (extendLast_pushToLast f.unop z.2).symm }
  h₀ := by
    ext a x
    refine Subtype.ext ?_
    refine (congrArg (act Z · x.1) (?_ : pushToLast (p := a.unop.len)
      ((SSet.ι₀.app a x).2) = 𝟙 _)).trans (act_id Z x.1)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    induction j using Fin.lastCases with
    | last => exact pushToLast_last _
    | cast j => exact (pushToLast_castSucc _ j).trans (if_pos rfl)
  h₁ := by
    ext a x
    refine Subtype.ext ?_
    change act Z (pushToLast (p := a.unop.len) ((SSet.ι₁.app a x).2)) x.1 =
      act Z (extendLast (m := a.unop.len) (n := 0) (SimplexCategory.isTerminalZero.from _))
        (act Z (SimplexCategory.isTerminalZero.from ⦋1⦌) ((T.vertex i).app l (point l)))
    rw [← act_comp, ← (show act Z (lastVertex (a.unop.len + 1)) x.1 = (T.vertex i).app l (point l)
      from x.2), ← act_comp]
    refine congrArg (act Z · x.1) ?_
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    induction j using Fin.lastCases with
    | last => exact pushToLast_last _
    | cast j =>
      exact (pushToLast_castSucc _ j).trans (if_neg (show ¬(1 : Fin 2) = 0 by decide))
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The chains ending at a vertex are weakly contractible in each degree of the second index. -/
theorem isWeakEquivalence_stage_from :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((T.stage i).flip.obj l)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const (T.endVertex i l)) ?_
    (congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [SSet.comp_const]
  exact (HomotopyClass.mk_eq_of_homotopy (T.contraction i l)).symm

variable (hZ : HasExtensions Z)

/-- The colimit over the tower is weakly contractible in each degree of the second index. -/
theorem isWeakEquivalence_total_from :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((T.total hZ).flip.obj l)) := by
  let G := flipFunctor SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ (Type u) ⋙ (evaluation _ SSet.{u}).obj l
  let d : Cocone ((Functor.const ℕ).obj (Δ[0] : SSet.{u})) :=
    { pt := Δ[0]
      ι := { app := fun _ => 𝟙 _ } }
  have hd : IsColimit d :=
    { desc := fun s => s.ι.app 0
      fac := fun s j => by
        refine (Category.id_comp _).trans ?_
        have h := s.w (homOfLE (Nat.zero_le j))
        exact h.symm.trans (Category.id_comp _)
      uniq := fun s m hm => (Category.id_comp _).symm.trans (hm 0) }
  have hc : IsColimit (G.mapCocone (colimit.cocone (T.sequence hZ))) :=
    evaluationJointlyReflectsColimits _ fun a => T.isColimitTotal hZ a l
  exact CobordismProgram.isWeakEquivalence_of_isColimit
    (F := T.sequence hZ ⋙ G) (G := (Functor.const ℕ).obj (Δ[0] : SSet.{u}))
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
    (fun j => T.isWeakEquivalence_stage_from j l) hc hd _
    fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The diagonal does not change under exchanging the two indices. -/
def transposeDiag (W : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : diag.obj W ⟶ diag.obj W.flip where
  app _ := ↾fun y => y
  naturality a a' f := by
    ext y
    refine (diag_map_apply W f y).trans ?_
    refine Eq.trans ?_ (diag_map_apply W.flip f y).symm
    change act W f.unop ((W.obj (op a.unop)).map f y) =
      (W.obj a').map f (act W f.unop y)
    exact (map_act W f.unop f y).symm

/-- **The diagonal of the colimit over the tower is weakly contractible.** -/
theorem isWeakEquivalence_diag_total :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (diag.obj (T.total hZ))) := by
  let K : SimplexCategoryᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj (Δ[0] : SSet.{u})
  let β : (T.total hZ).flip ⟶ K :=
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have h₁ : IsWeakEquivalence (transposeDiag (T.total hZ)) :=
    isWeakEquivalence_of_bijective _ fun _ => Function.bijective_id
  have h₂ := isWeakEquivalence_diag_map β fun a => T.isWeakEquivalence_total_from a hZ
  have h₃ : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (diag.obj K)) :=
    isWeakEquivalence_of_bijective _ fun a =>
      ⟨fun x y _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _),
        fun s => ⟨s, SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩
  convert (h₁.comp h₂).comp h₃ using 1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end Tower

end StableMappingClass.GroupCompletion

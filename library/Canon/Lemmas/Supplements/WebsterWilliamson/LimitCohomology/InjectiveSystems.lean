import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.CofreeSystems

/-!
# Injective projective systems

The members of an injective projective system of objects of an abelian category with enough
injective objects are injective, and the maps between them are split epimorphisms: the system is a
direct summand of a system whose `n`-th member is the sum of the first `n + 1` members of a family
of injective objects.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace Supplements.Towers

variable {C : Type*} [Category* C] [Abelian C]

/-- An injective projective system is a direct summand of a system of sums of injective objects. -/
theorem exists_retract_cofree [EnoughInjectives C] (J : ℕᵒᵖ ⥤ C) [Injective J] :
    ∃ W : Discrete ℕ ⥤ C, (∀ n, Injective (W.obj n)) ∧ Nonempty (Retract J (cofree W)) := by
  let W : Discrete ℕ ⥤ C := Discrete.functor fun n ↦ Injective.under (J.obj (op n))
  let f : ((Functor.whiskeringLeft _ _ C).obj (Discrete.functor op)).obj J ⟶ W :=
    Discrete.natTrans fun n ↦ Injective.ι _
  let g : J ⟶ cofree W := cofreeEquiv J W f
  have (n : ℕᵒᵖ) : Mono (g.app n) := by
    have h : g.app n ≫ cofreeπ W n.unop = Injective.ι (J.obj n) :=
      congr(($((cofreeEquiv J W).symm_apply_apply f)).app ⟨n.unop⟩)
    exact mono_of_mono_fac h
  have : Mono g := NatTrans.mono_of_mono_app g
  exact ⟨W, fun n ↦ inferInstanceAs (Injective (Injective.under _)),
    ⟨⟨g, Injective.factorThru (𝟙 J) g, Injective.comp_factorThru _ _⟩⟩⟩

/-- The members of a system of sums of injective objects are injective. -/
theorem injective_cofreeObj {W : Discrete ℕ ⥤ C} (hW : ∀ n, Injective (W.obj n)) :
    ∀ n, Injective (cofreeObj W n)
  | 0 => hW ⟨0⟩
  | n + 1 =>
    have := hW ⟨n + 1⟩
    have := injective_cofreeObj hW n
    inferInstanceAs (Injective (W.obj ⟨n + 1⟩ ⊞ cofreeObj W n))

/-- The members of an injective projective system are injective, and the maps between them have
sections. -/
theorem injective_obj_and_isSplitEpi_map [EnoughInjectives C] (J : ℕᵒᵖ ⥤ C) [Injective J] (n : ℕ) :
    Injective (J.obj (op n)) ∧ IsSplitEpi (J.map (homOfLE n.le_succ).op) := by
  obtain ⟨W, hW, ⟨r⟩⟩ := exists_retract_cofree J
  have : Injective (((evaluation _ _).obj (op n)).obj (cofree W)) := injective_cofreeObj hW n
  refine ⟨(r.map ((evaluation _ _).obj (op n))).injective, ⟨⟨r.i.app (op n) ≫
    (biprod.inr : cofreeObj W n ⟶ W.obj ⟨n + 1⟩ ⊞ _) ≫ r.r.app (op (n + 1)), ?_⟩⟩⟩
  have h₁ := r.r.naturality (homOfLE n.le_succ).op
  have h₂ : (biprod.inr : cofreeObj W n ⟶ W.obj ⟨n + 1⟩ ⊞ _) ≫
      (cofree W).map (homOfLE n.le_succ).op = 𝟙 _ :=
    (congrArg (biprod.inr ≫ ·) (cofree_map W n)).trans biprod.inr_snd
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))))).trans congr(($r.retract).app (op n)))

end Supplements.Towers

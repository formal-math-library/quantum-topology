import Canon.Lemmas.MainEquivalence.Push.CompositeBaseChange
import Canon.Lemmas.MainEquivalence.Push.PrecomposedPushes
import Canon.Lemmas.MainEquivalence.Push.PushPrestack

/-!
# Base changes of a bundle and of its push

Let the push of a bundle have a push itself, and let it be the push of the bundle for the composite
of the contractions. Then this holds after base changes.

## Main result

* `MainEquivalence.TypePush.Push.exists_baseChange_trans`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry

namespace MainEquivalence.TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c₁ c c₀ : Contraction P} {c₁' c' c₀' : Contraction M} {V V₀ V₁ : BunPoint X M}
  {t : TypePush c' V V₀} {h' : c₁'.IsComposite c' c₀'} {t₀ : TypePush c₀' V₀ V₁}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun} {E₁ : BundlesOfType X π V₁}

/-- **Base changes of a push that has a push.** Let `y` be the push of `z`, and let their pushes
agree. For each base change of `z`, there is one of `y` with these properties. -/
theorem Push.exists_baseChange_trans (h : c₁.IsComposite c c₀)
    {z Z : ((t.trans h' t₀ l hl).pushPrestack c₁ E₁).obj} {y : (t₀.pushPrestack c₀ E₁).obj}
    (p : t.Push c z.1 y.1) (hp : p.trans h y.2 = z.2) (m : z ⟶ Z) :
    ∃ (Y : (t₀.pushPrestack c₀ E₁).obj) (n : y ⟶ Y) (q : t.Push c Z.1 Y.1), IsIso q.base ∧
      q.trans h Y.2 = Z.2 ∧ n.1.right.map ≫ q.base = p.base ≫ m.1.right.map := by
  obtain ⟨Y, n, hn⟩ := (t₀.pushPrestack c₀ E₁).exists_lift y (p.base ≫ m.1.right.map)
  have hY : Y.1.right.algebra = Z.1.right.algebra :=
    @IsHomLift.codomain_eq _ _ _ _ (t₀.pushPrestack c₀ E₁).p _ _ _ _ _ n hn
  have hn' : n.1.right.map ≫ eqToHom hY = p.base ≫ m.1.right.map := by
    refine (congrArg (· ≫ eqToHom hY)
      (@IsHomLift.fac' _ _ _ _ (t₀.pushPrestack c₀ E₁).p _ _ _ _ _ n hn)).trans ?_
    refine (congrArg (· ≫ eqToHom hY) (Category.id_comp _)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := (p.baseChange m.1).existsUnique_precomp n.1 hn'
  refine ⟨Y, n, q, hq ▸ inferInstance, ?_, hq ▸ hn'⟩
  have hY' : y.2.baseChange n.1 = Y.2 := n.2
  have hZ : z.2.baseChange m.1 = Z.2 := m.2
  refine (congrArg (q.trans h) hY'.symm).trans ((q.precomp_trans h n.1 y.2).symm.trans ?_)
  exact (congrArg (fun p => p.trans (h' := h') (hl := hl) h y.2) hq').trans
    ((p.baseChange_trans h m.1 y.2).trans ((congrArg (fun p => p.baseChange m.1) hp).trans hZ))

end MainEquivalence.TypePush

end

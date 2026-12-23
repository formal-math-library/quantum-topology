/-
The rule of a gluing followed by a capping from the series of its cut.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingSeries

/-!
# The rule of a gluing followed by a capping

The closed manifold of a capping of a glued piece is cut into the two factors and solid tori.  If
its series is the series of the tuples of the pieces, shifted by the shift of the gluing against
the total shift of the capping, and the series of every solid torus is killed to a sign by its core
less one, then the product of the series of the factors, shifted and pushed forward, is the factor
of the capping times the closed series.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.two_nsmul_glueShift_add`: the centres.
* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_glue_eq_seriesAction_factor`: the rule.
-/

open Set Function Module GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (T : ∀ {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M),
    FillingTorus f.filling)
  {E₁ E₂ M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Glue E₁ E₂ M)
  (c : Capping M)

/-- The pieces of the cut of a gluing followed by a capping. -/
abbrev gluePiece (E₁ E₂ : (ofDegree fillSign glueSign).Piece) :
    Option (Unit ⊕ c.Tori) → TorusManifold :=
  TorusManifold.headed E₁.manifold (Sum.elim (fun _ : Unit => E₂.manifold) (c.torus T))

/-- Their centres: those of the factors and the cores. -/
def glueCentre (E₁ E₂ : (ofDegree fillSign glueSign).Piece) :
    ∀ a, (c.gluePiece T E₁ E₂ a).H
  | none => E₁.base.1
  | some (.inl _) => E₂.base.1
  | some (.inr j) => c.torusCore T j

/-- **The centres of the cut** add up to that of the closed manifold and twice the shift of the
gluing against the total shift. -/
theorem two_nsmul_glueShift_add :
    2 • (c.incl f.shift - c.totalShift) + c.closed.base.1 =
      ∑ a, TorusManifold.mapH ((c.glueCut T f).incl a) (c.glueCentre T E₁ E₂ a) := by
  have key : ∀ {G ι : Type} [AddCommGroup G] [Fintype ι] (g : Option (Unit ⊕ ι) → G) (h : ι → G)
      (a b m z s t : G), g none = a → g (some (.inl ())) = b → (∀ j, g (some (.inr j)) = h j) →
      m + 2 • s = a + b → 2 • t + (m + ∑ j, h j) = z → 2 • (s - t) + z = ∑ x, g x := by
    intro G ι _ _ g h a b m z s t ha hb hh hm hz
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_unique,
      show (default : Unit) = () from rfl, ha, hb, ← hz, smul_sub, ← add_assoc a b, ← hm]
    simp only [hh]
    abel
  refine key _ (c.closedCore T) (c.incl (f.gluing.inclH₁ E₁.base.1))
    (c.incl (f.gluing.inclH₂ E₂.base.1)) (c.incl M.base.1) _ _ _
    (DFunLike.congr_fun (c.mapH_glueCut_none T f) _) (DFunLike.congr_fun (c.mapH_glueCut_inl T f) _)
    (fun j => c.mapH_glueCut_inr T f j) ?_ (c.two_nsmul_totalShift_add T)
  rw [← map_add c.incl (f.gluing.inclH₁ _), ← f.isComparison.1, map_add, map_nsmul]

variable {d : ∀ a, (c.gluePiece T E₁ E₂ a).Data (c.gluePiece T E₁ E₂ a).basisH}
  {sg : ∀ a, (d a).Zero → ℤ}

/-- **The rule of a gluing followed by a capping** from the series of the tuples of its cut. -/
theorem mapSeries_glue_eq_seriesAction_factor {β : c.closed.manifold.H →+ ℤ}
    (hfinite : ∀ a k, {z | β (TorusManifold.mapH ((c.glueCut T f).incl a)
      ((d a).relClass (c.glueCentre T E₁ E₂ a) z)) ≤ k}.Finite)
    {τ : c.Tori → ℤˣ}
    (hτ : ∀ j, seriesAction (single (c.closedCore T j) 1 - 1)
      (mapSeries (fun z => TorusManifold.mapH ((c.glueCut T f).incl (some (.inr j)))
        ((d (some (.inr j))).relClass (c.glueCentre T E₁ E₂ (some (.inr j))) z))
          (sg (some (.inr j)))) =
      ⇑(single (0 : c.closed.manifold.H) (τ j : ℤ)).coeff)
    {ε : ℤˣ} (hε : ε * f.sign * ∏ j, τ j = c.totalSign) {J : c.closed.manifold.H → ℤ}
    (hJ : J = seriesAction (single (c.incl f.shift - c.totalShift) (ε : ℤ))
      (mapSeries (fun z : ∀ a, (d a).Zero => ∑ a, TorusManifold.mapH ((c.glueCut T f).incl a)
        ((d a).relClass (c.glueCentre T E₁ E₂ a) (z a))) fun z => ∏ a, sg a (z a))) :
    mapSeries c.incl (seriesAction (single f.shift (f.sign : ℤ))
        (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
          (prodSeries (mapSeries ((d none).relClass E₁.base.1) (sg none))
            (mapSeries ((d (some (.inl ()))).relClass E₂.base.1) (sg (some (.inl ()))))))) =
      seriesAction c.factor J := by
  let cl : ∀ a, (d a).Zero → c.closed.manifold.H := fun a z =>
    TorusManifold.mapH ((c.glueCut T f).incl a) ((d a).relClass (c.glueCentre T E₁ E₂ a) z)
  have hb : ∀ a, IsFiniteBelow (fun z => β (cl a z)) (sg a) := fun a k =>
    (hfinite a k).subset fun z hz => hz.2
  -- the factors, pushed to the closed manifold
  let F₁ := mapSeries ((d none).relClass E₁.base.1) (sg none)
  let F₂ := mapSeries ((d (some (.inl ()))).relClass E₂.base.1) (sg (some (.inl ())))
  have e₁ : ∀ z, c.incl (f.gluing.inclH₁ ((d none).relClass E₁.base.1 z)) = cl none z := fun z =>
    (DFunLike.congr_fun (c.mapH_glueCut_none T f) _).symm
  have e₂ : ∀ z, c.incl (f.gluing.inclH₂ ((d (some (.inl ()))).relClass E₂.base.1 z)) =
      cl (some (.inl ())) z := fun z => (DFunLike.congr_fun (c.mapH_glueCut_inl T f) _).symm
  have h₁ : IsFiniteBelow (β.comp (c.incl.comp f.gluing.inclH₁)) F₁ :=
    IsFiniteBelow.mapSeries (π := (d none).relClass E₁.base.1)
      (ψ := β.comp (c.incl.comp f.gluing.inclH₁)) fun k =>
        (hb none k).subset fun z hz => ⟨hz.1, le_of_eq_of_le (congrArg β (e₁ z)).symm hz.2⟩
  have h₂ : IsFiniteBelow (β.comp (c.incl.comp f.gluing.inclH₂)) F₂ :=
    IsFiniteBelow.mapSeries (π := (d (some (.inl ()))).relClass E₂.base.1)
      (ψ := β.comp (c.incl.comp f.gluing.inclH₂)) fun k =>
        (hb _ k).subset fun z hz => ⟨hz.1, le_of_eq_of_le (congrArg β (e₂ z)).symm hz.2⟩
  have hpair : mapSeries c.incl
      (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂) (prodSeries F₁ F₂)) =
      mapSeries (fun z : (d none).Zero × (d (some (.inl ()))).Zero => cl none z.1 + cl _ z.2)
        fun z => sg none z.1 * sg _ z.2 := by
    have hfin₁ := fun y => (hb none).finite_fibre_of_factor (π := cl none) (ψ := β) y
    have hfin₂ := fun y =>
      (hb (some (.inl ()))).finite_fibre_of_factor (π := cl (some (.inl ()))) (ψ := β) y
    have g₁ : mapSeries (c.incl.comp f.gluing.inclH₁) F₁ = mapSeries (cl none) (sg none) := by
      refine (mapSeries_comp fun y => (hfin₁ y).subset fun z hz => ⟨hz.1, ?_⟩).trans ?_
      · exact (e₁ z).symm.trans hz.2
      · exact congrArg (fun F => mapSeries F (sg none)) (funext e₁)
    have g₂ : mapSeries (c.incl.comp f.gluing.inclH₂) F₂ =
        mapSeries (cl (some (.inl ()))) (sg (some (.inl ()))) := by
      refine (mapSeries_comp fun y => (hfin₂ y).subset fun z hz => ⟨hz.1, ?_⟩).trans ?_
      · exact (e₂ z).symm.trans hz.2
      · exact congrArg (fun F => mapSeries F (sg (some (.inl ())))) (funext e₂)
    have hsum : IsFiniteBelow (fun z : (d none).Zero × (d (some (.inl ()))).Zero =>
        β (cl none z.1 + cl _ z.2)) (prodSeries (sg none) (sg (some (.inl ())))) := by
      simpa [map_add] using (hb none).prodSeries (hb (some (.inl ())))
    rw [mapSeries_mapSeries_coprod h₁ h₂, g₁, g₂, ← mapSeries_prodMap hfin₁ hfin₂,
      mapSeries_comp fun y => hsum.finite_fibre_of_factor
        (π := fun z : (d none).Zero × (d (some (.inl ()))).Zero => cl none z.1 + cl _ z.2)
        (ψ := β) y]
    rfl
  have hcop : IsFiniteBelow (β.comp c.incl)
      (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂) (prodSeries F₁ F₂)) :=
    IsFiniteBelow.mapSeries (π := f.gluing.inclH₁.coprod f.gluing.inclH₂) (ψ := β.comp c.incl)
      (by simpa [map_add] using h₁.prodSeries h₂)
  -- the factors as one family
  let V : Option c.Tori → Type := fun a =>
    a.elim ((d none).Zero × (d (some (.inl ()))).Zero) fun j => (d (some (.inr j))).Zero
  let cv : ∀ a, V a → c.closed.manifold.H := fun
    | none => fun z => cl none z.1 + cl _ z.2
    | some j => cl (some (.inr j))
  let sv : ∀ a, V a → ℤ := fun
    | none => fun z => sg none z.1 * sg _ z.2
    | some j => sg (some (.inr j))
  have hv : ∀ a, IsFiniteBelow (fun z => β (cv a z)) (sv a) := fun
    | none => fun k => by
      have h := (hb none).prodSeries (hb (some (.inl ()))) k
      exact h.subset fun z hz => ⟨hz.1, le_of_eq_of_le (map_add β _ _).symm hz.2⟩
    | some j => hb _
  have hmain := mapSeries_eq_seriesAction_of_tuples (W := V) (cl := cv) (sg := sv) hv
    (c := c.closedCore T) (t := fun _ => 0) (σ := τ) hτ (c.incl f.shift - c.totalShift) ε
    (J := J) (hJ.trans (congrArg _ ((mapSeries_sum_option_sum cl sg).trans ?_)))
  swap
  · congr 1 <;> funext z
    · exact Finset.sum_congr rfl fun a _ => by cases a <;> rfl
    · exact Finset.prod_congr rfl fun a _ => by cases a <;> rfl
  refine (mapSeries_seriesAction hcop (single f.shift (f.sign : ℤ))).trans ?_
  rw [hpair, mapDomain_single]
  refine (congrArg _ hmain).trans ?_
  rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, single_mul_single, c.factor_eq T,
    ← Units.val_mul, Finset.sum_const_zero, add_zero]
  congr 3
  · congr 1
    · abel
    · rw [Int.units_inv_eq_self, ← hε, mul_left_comm, mul_assoc]

end SeibergWitten.TorsionSide.Comparison.Capping

end

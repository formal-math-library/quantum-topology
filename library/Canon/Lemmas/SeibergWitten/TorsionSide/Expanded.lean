import Canon.Lemmas.SeibergWitten.TorsionSide.Interface

/-!
# The valuation of a multiplicative family of fractions

The torsion of a piece bounded by tori is a fraction `x / ∏ (g - 1)` whose denominators are
non-zero in every admissible class.  If these fractions multiply under filling and gluing, their
expansions are a valuation of the torus system: this is how the torsion enters the uniqueness
theorem, and it reduces the rules for the expanded torsion to identities in group rings.

* `SeibergWitten.TorsionSide.Fractions`: such a family.
* `SeibergWitten.TorsionSide.Fractions.valuation`: its expansions.
-/

open GroupRing AddMonoidAlgebra

namespace GroupRing

variable {G G₁ G₂ R : Type*} [AddCommGroup G] [AddCommGroup G₁] [AddCommGroup G₂] [CommRing R]

/-- The product of the elements `g - 1` over a list. -/
noncomputable def listDenominator (l : List G) : AddMonoidAlgebra R G :=
  (l.map fun g => single g 1 - 1).prod

theorem listDenominator_cons (g : G) (l : List G) :
    (listDenominator (g :: l) : AddMonoidAlgebra R G) = (single g 1 - 1) * listDenominator l :=
  List.prod_cons

theorem listDenominator_append (l l' : List G) :
    (listDenominator (l ++ l') : AddMonoidAlgebra R G) =
      listDenominator l * listDenominator l' := by
  simp [listDenominator]

theorem mapDomain_listDenominator (π : G₁ →+ G) (l : List G₁) :
    AddMonoidAlgebra.mapDomain π (listDenominator l : AddMonoidAlgebra R G₁) =
      listDenominator (l.map π) := by
  rw [← mapDomainRingHom_apply, listDenominator, listDenominator, map_list_prod, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply]
  rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single]

omit [AddCommGroup G] [AddCommGroup G₁] [AddCommGroup G₂] in
theorem mapDomain_mapDomain (π : G₁ → G₂) (ρ : G₂ → G) (x : AddMonoidAlgebra R G₁) :
    AddMonoidAlgebra.mapDomain ρ (AddMonoidAlgebra.mapDomain π x) =
      AddMonoidAlgebra.mapDomain (ρ ∘ π) x := by
  simp [AddMonoidAlgebra.mapDomain, Finsupp.mapDomain_comp]

/-- A series finite below and killed by such a product, none of whose `φ g` vanishes, is
zero. -/
theorem eq_zero_of_seriesAction_listDenominator {φ : G →+ ℤ} {l : List G}
    (hl : ∀ g ∈ l, φ g ≠ 0) {f : G → R} (hf : IsFiniteBelow φ f)
    (h : seriesAction (listDenominator l) f = 0) : f = 0 := by
  induction l generalizing f with
  | nil => simpa [listDenominator] using h
  | cons g l ih =>
    rw [listDenominator_cons, mul_comm, map_mul, Module.End.mul_apply] at h
    exact eq_zero_of_seriesAction_single_sub_one (hl g List.mem_cons_self) hf
      (ih (fun a ha => hl a (List.mem_cons_of_mem g ha)) (hf.seriesAction _) h)

theorem eq_of_seriesAction_listDenominator {φ : G →+ ℤ} {l : List G}
    (hl : ∀ g ∈ l, φ g ≠ 0) {f f' : G → R} (hf : IsFiniteBelow φ f) (hf' : IsFiniteBelow φ f')
    (h : seriesAction (listDenominator l) f = seriesAction (listDenominator l) f') : f = f' :=
  sub_eq_zero.1 (eq_zero_of_seriesAction_listDenominator hl (hf.sub hf')
    (by rw [map_sub, h, sub_self]))

/-- The action on the first factor of an exterior product. -/
theorem seriesAction_inl_prodSeries (s : AddMonoidAlgebra R G₁) (f : G₁ → R) (g : G₂ → R) :
    seriesAction (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G₁ G₂) s) (prodSeries f g) =
      prodSeries (seriesAction s f) g := by
  induction s using AddMonoidAlgebra.induction_linear with
  | zero => funext p; simp
  | add x y hx hy => funext p; simp [mapDomain_add, hx, hy, add_mul]
  | single a r => funext p; simp [mul_assoc]

/-- The action on the second factor of an exterior product. -/
theorem seriesAction_inr_prodSeries (s : AddMonoidAlgebra R G₂) (f : G₁ → R) (g : G₂ → R) :
    seriesAction (AddMonoidAlgebra.mapDomain (AddMonoidHom.inr G₁ G₂) s) (prodSeries f g) =
      prodSeries f (seriesAction s g) := by
  induction s using AddMonoidAlgebra.induction_linear with
  | zero => funext p; simp
  | add x y hx hy => funext p; simp [mapDomain_add, hx, hy, mul_add]
  | single a r => funext p; simp; ring

/-- The exterior product of two finite series is their product in the group algebra of the
product. -/
theorem coeff_inl_mul_inr (x : AddMonoidAlgebra R G₁) (y : AddMonoidAlgebra R G₂) :
    ⇑(AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G₁ G₂) x *
      AddMonoidAlgebra.mapDomain (AddMonoidHom.inr G₁ G₂) y).coeff =
      prodSeries ⇑x.coeff ⇑y.coeff := by
  have hy : prodSeries ⇑(1 : AddMonoidAlgebra R G₁).coeff ⇑y.coeff =
      ⇑(AddMonoidAlgebra.mapDomain (AddMonoidHom.inr G₁ G₂) y).coeff := by
    classical
    funext ⟨a, b⟩
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp_all [mapDomain_add, mul_add]
    | single c r =>
      simp only [prodSeries_apply, mapDomain_single, coeff_single, one_def,
        AddMonoidHom.inr_apply, Finsupp.single_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
  rw [← seriesAction_coeff, ← hy, seriesAction_inl_prodSeries, seriesAction_coeff, mul_one]

end GroupRing

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

/-- A fraction for each piece, with denominators non-zero in every admissible class, which
multiply under filling and gluing. -/
structure Fractions (𝒯 : TorusSystem.{u, v, w}) where
  /-- The numerators. -/
  num : ∀ E, AddMonoidAlgebra ℤ (𝒯.H E)
  /-- The elements `g` of the denominators `∏ (g - 1)`. -/
  den : ∀ E, List (𝒯.H E)
  /-- They are non-zero in every admissible class. -/
  ne_zero : ∀ {E α}, 𝒯.IsAdmissible E α → ∀ g ∈ den E, α g ≠ 0
  /-- Filling divides by `core - 1`. -/
  mapDomain_fillIncl : ∀ {E M} (f : 𝒯.Filling E M),
    AddMonoidAlgebra.mapDomain (𝒯.fillIncl f) (num E) * listDenominator (den M) =
      AddMonoidAlgebra.mapDomain (𝒯.fillIncl f) (listDenominator (den E)) *
        (single (𝒯.fillShift f) (𝒯.fillSign f : ℤ) * (single (𝒯.core f) 1 - 1)) * num M
  /-- Gluing multiplies. -/
  num_glue : ∀ {E₁ E₂ M} (f : 𝒯.Gluing E₁ E₂ M),
    num M * AddMonoidAlgebra.mapDomain (𝒯.incl₁ f) (listDenominator (den E₁)) *
        AddMonoidAlgebra.mapDomain (𝒯.incl₂ f) (listDenominator (den E₂)) =
      listDenominator (den M) * single (𝒯.glueShift f) (𝒯.glueSign f : ℤ) *
        (AddMonoidAlgebra.mapDomain (𝒯.incl₁ f) (num E₁) *
          AddMonoidAlgebra.mapDomain (𝒯.incl₂ f) (num E₂))

namespace Fractions

variable {𝒯 : TorusSystem.{u, v, w}} (P : Fractions 𝒯)

/-- The expansion of the fraction of `E` exists, for the whole chamber of an admissible
class. -/
theorem exists_series {E : 𝒯.Piece} {α : 𝒯.H E →+ ℤ} (h : 𝒯.IsAdmissible E α) :
    ∃ f : 𝒯.H E → ℤ, seriesAction (listDenominator (P.den E)) f = ⇑(P.num E).coeff ∧
      ∀ φ : 𝒯.H E →+ ℤ, (∀ g ∈ P.den E, 0 < α g * φ g) → IsFiniteBelow φ f := by
  obtain ⟨f, hf, hfin⟩ := exists_seriesAction_prod_eq (φ₀ := α)
    (Finset.univ : Finset (Fin (P.den E).length)) (fun i => (P.den E).get i) ⇑(P.num E).coeff
    (fun i _ => P.ne_zero h _ (List.get_mem _ _))
    fun _ _ => isFiniteBelow_of_finite (P.num E).coeff.hasFiniteSupport
  refine ⟨f, ?_, fun φ hφ => hfin φ fun i _ => hφ _ (List.get_mem _ _)⟩
  rw [← hf]
  congr 2
  rw [listDenominator, ← Fin.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get (P.den E), List.map_ofFn]
  rfl

open Classical in
/-- The expansion of the fraction of `E` for the class `α`; zero for a class which is not
admissible. -/
noncomputable def series (E : 𝒯.Piece) (α : 𝒯.H E →+ ℤ) : 𝒯.H E → ℤ :=
  if h : 𝒯.IsAdmissible E α then (P.exists_series h).choose else 0

theorem seriesAction_series {E : 𝒯.Piece} {α : 𝒯.H E →+ ℤ} (h : 𝒯.IsAdmissible E α) :
    seriesAction (listDenominator (P.den E)) (P.series E α) = ⇑(P.num E).coeff := by
  rw [series, dif_pos h]
  exact (P.exists_series h).choose_spec.1

theorem isFiniteBelow_series {E : 𝒯.Piece} {α φ : 𝒯.H E →+ ℤ} (h : 𝒯.IsAdmissible E α)
    (hφ : ∀ g ∈ P.den E, 0 < α g * φ g) : IsFiniteBelow φ (P.series E α) := by
  rw [series, dif_pos h]
  exact (P.exists_series h).choose_spec.2 φ hφ

theorem isFiniteBelow_series_self {E : 𝒯.Piece} {α : 𝒯.H E →+ ℤ} (h : 𝒯.IsAdmissible E α) :
    IsFiniteBelow α (P.series E α) :=
  P.isFiniteBelow_series h fun g hg => mul_self_pos.2 (P.ne_zero h g hg)

/-- **The expansions of a multiplicative family of fractions form a valuation.** -/
noncomputable def valuation : Valuation 𝒯 where
  series := P.series
  isFiniteBelow := P.isFiniteBelow_series_self
  series_eq {E α β} hseg := by
    have hα : 𝒯.IsAdmissible E α := by simpa using hseg 1 0 (by simp)
    have hβ : 𝒯.IsAdmissible E β := by simpa using hseg 0 1 (by simp)
    have hsign : ∀ g ∈ P.den E, 0 < α g * β g := fun g hg => by
      rcases lt_trichotomy (α g * β g) 0 with hlt | heq | hgt
      · exfalso
        refine P.ne_zero (hseg (β g).natAbs (α g).natAbs
          (Or.inl (Int.natAbs_ne_zero.2 (P.ne_zero hβ g hg)))) g hg ?_
        simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul,
          Int.natCast_natAbs]
        rcases mul_neg_iff.1 hlt with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [abs_of_neg hb, abs_of_pos ha]
          ring
        · rw [abs_of_pos hb, abs_of_neg ha]
          ring
      · exact absurd heq (mul_ne_zero (P.ne_zero hα g hg) (P.ne_zero hβ g hg))
      · exact hgt
    exact eq_of_seriesAction_listDenominator (P.ne_zero hβ) (P.isFiniteBelow_series hα hsign)
      (P.isFiniteBelow_series_self hβ)
      ((P.seriesAction_series hα).trans (P.seriesAction_series hβ).symm)
  mapSeries_fillIncl {E M} f α h := by
    have hM := ((𝒯.isAdmissible_fill f α).1 h).1
    have hJE := P.isFiniteBelow_series_self h
    refine eq_of_seriesAction_listDenominator (φ := α)
      (l := (P.den E).map (𝒯.fillIncl f) ++ P.den M) ?_
      (IsFiniteBelow.mapSeries (ψ := α) hJE) ((P.isFiniteBelow_series_self hM).seriesAction _) ?_
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
        exact P.ne_zero h a ha
      · exact P.ne_zero hM g hg
    rw [listDenominator_append, ← mapDomain_listDenominator]
    set A := AddMonoidAlgebra.mapDomain (𝒯.fillIncl f) (listDenominator (P.den E) :
      AddMonoidAlgebra ℤ (𝒯.H E))
    set D : AddMonoidAlgebra ℤ (𝒯.H M) := listDenominator (P.den M)
    set c : AddMonoidAlgebra ℤ (𝒯.H M) :=
      single (𝒯.fillShift f) (𝒯.fillSign f : ℤ) * (single (𝒯.core f) 1 - 1)
    have e₁ : seriesAction A (mapSeries (𝒯.fillIncl f) (P.series E (α.comp (𝒯.fillIncl f)))) =
        ⇑(AddMonoidAlgebra.mapDomain (𝒯.fillIncl f) (P.num E)).coeff := by
      rw [← mapSeries_seriesAction (ψ := α) hJE, P.seriesAction_series h, mapSeries_coeff]
    calc seriesAction (A * D) (mapSeries (𝒯.fillIncl f) (P.series E (α.comp (𝒯.fillIncl f))))
        = ⇑(D * AddMonoidAlgebra.mapDomain (𝒯.fillIncl f) (P.num E)).coeff := by
          rw [mul_comm A D, map_mul, Module.End.mul_apply, e₁, seriesAction_coeff]
      _ = ⇑(A * c * P.num M).coeff := by rw [mul_comm D, P.mapDomain_fillIncl f]
      _ = seriesAction (A * D) (seriesAction c (P.series M α)) := by
          rw [← seriesAction_coeff, ← P.seriesAction_series hM, ← Module.End.mul_apply, ← map_mul,
            ← Module.End.mul_apply, ← map_mul, mul_right_comm]
  series_glue {E₁ E₂ M} f α h₁ h₂ := by
    have hM := 𝒯.isAdmissible_glue f α h₁ h₂
    have hf₁ := P.isFiniteBelow_series_self h₁
    have hf₂ := P.isFiniteBelow_series_self h₂
    set i := (𝒯.incl₁ f).coprod (𝒯.incl₂ f) with hi
    have hfin : IsFiniteBelow (α.comp i)
        (prodSeries (P.series E₁ (α.comp (𝒯.incl₁ f))) (P.series E₂ (α.comp (𝒯.incl₂ f)))) := by
      simpa [hi, Function.comp_def, map_add] using hf₁.prodSeries hf₂
    refine eq_of_seriesAction_listDenominator (φ := α)
      (l := P.den M ++ ((P.den E₁).map (𝒯.incl₁ f) ++ (P.den E₂).map (𝒯.incl₂ f))) ?_
      (P.isFiniteBelow_series_self hM)
      ((IsFiniteBelow.mapSeries (ψ := α) hfin).seriesAction _) ?_
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact P.ne_zero hM g hg
      rcases List.mem_append.1 hg with hg | hg <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
      · exact P.ne_zero h₁ a ha
      · exact P.ne_zero h₂ a ha
    simp only [listDenominator_append, ← mapDomain_listDenominator]
    set d₁ := AddMonoidAlgebra.mapDomain (𝒯.incl₁ f) (listDenominator (P.den E₁) :
      AddMonoidAlgebra ℤ (𝒯.H E₁))
    set d₂ := AddMonoidAlgebra.mapDomain (𝒯.incl₂ f) (listDenominator (P.den E₂) :
      AddMonoidAlgebra ℤ (𝒯.H E₂))
    set c : AddMonoidAlgebra ℤ (𝒯.H M) := single (𝒯.glueShift f) (𝒯.glueSign f : ℤ)
    set D : AddMonoidAlgebra ℤ (𝒯.H M) := listDenominator (P.den M)
    have hprod : seriesAction (d₁ * d₂) (mapSeries i
        (prodSeries (P.series E₁ (α.comp (𝒯.incl₁ f))) (P.series E₂ (α.comp (𝒯.incl₂ f))))) =
        ⇑(AddMonoidAlgebra.mapDomain (𝒯.incl₁ f) (P.num E₁) *
          AddMonoidAlgebra.mapDomain (𝒯.incl₂ f) (P.num E₂)).coeff := by
      have hd₁ : d₁ = AddMonoidAlgebra.mapDomain i (AddMonoidAlgebra.mapDomain
          (AddMonoidHom.inl (𝒯.H E₁) (𝒯.H E₂)) (listDenominator (P.den E₁))) := by
        have e : ⇑(𝒯.incl₁ f) = i ∘ AddMonoidHom.inl (𝒯.H E₁) (𝒯.H E₂) := by
          funext a
          simp [hi]
        rw [mapDomain_mapDomain, ← e]
      have hd₂ : d₂ = AddMonoidAlgebra.mapDomain i (AddMonoidAlgebra.mapDomain
          (AddMonoidHom.inr (𝒯.H E₁) (𝒯.H E₂)) (listDenominator (P.den E₂))) := by
        have e : ⇑(𝒯.incl₂ f) = i ∘ AddMonoidHom.inr (𝒯.H E₁) (𝒯.H E₂) := by
          funext a
          simp [hi]
        rw [mapDomain_mapDomain, ← e]
      rw [hd₁, hd₂, map_mul, Module.End.mul_apply, ← mapSeries_seriesAction (ψ := α) hfin,
        ← mapSeries_seriesAction (ψ := α) (hfin.seriesAction _), seriesAction_inr_prodSeries,
        seriesAction_inl_prodSeries, P.seriesAction_series h₁, P.seriesAction_series h₂,
        ← coeff_inl_mul_inr, mapSeries_coeff]
      congr 2
      rw [← mapDomainRingHom_apply, map_mul, mapDomainRingHom_apply, mapDomainRingHom_apply,
        mapDomain_mapDomain, mapDomain_mapDomain]
      congr 2 <;> funext a <;> simp [hi]
    set F := mapSeries i
      (prodSeries (P.series E₁ (α.comp (𝒯.incl₁ f))) (P.series E₂ (α.comp (𝒯.incl₂ f))))
    calc seriesAction (D * (d₁ * d₂)) (P.series M α)
        = ⇑(d₁ * d₂ * P.num M).coeff := by
          rw [mul_comm D, map_mul, Module.End.mul_apply, P.seriesAction_series hM,
            seriesAction_coeff]
      _ = ⇑(D * c * (AddMonoidAlgebra.mapDomain (𝒯.incl₁ f) (P.num E₁) *
            AddMonoidAlgebra.mapDomain (𝒯.incl₂ f) (P.num E₂))).coeff := by
          rw [← P.num_glue f]
          congr 2
          ring
      _ = seriesAction (D * (d₁ * d₂)) (seriesAction c F) := by
          rw [← seriesAction_coeff, ← hprod, ← Module.End.mul_apply, ← map_mul,
            ← Module.End.mul_apply, ← map_mul, mul_right_comm]

end Fractions

end SeibergWitten.TorsionSide

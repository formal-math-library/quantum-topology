import Canon.Lemmas.GroupRing.ConeSeries.Product

/-!
# Series of manifolds bounded by tori: the interface

The monopole series and the expanded torsion of a compact oriented three-manifold `E` bounded by
tori obey the same rules: they are series on `H₁(E)`, read through a base Euler structure and a
homology orientation, one for each integral class `α` which is non-zero on every boundary torus;
they depend on `α` only through its connected component; filling a torus divides by `core - 1`
and gluing multiplies.  This file records the rules.  The formal uniqueness theorem for such
series uses nothing else.

* `SeibergWitten.TorsionSide.TorusSystem`: pieces, their classes, fillings and gluings.
* `SeibergWitten.TorsionSide.Valuation`: series obeying the rules.
-/

open GroupRing AddMonoidAlgebra

namespace SeibergWitten.TorsionSide

universe u v w

/-- Pieces bounded by tori with their first homology, the admissible classes, the fillings of one
boundary torus by a solid torus and the gluings along tori.  A piece carries a base Euler
structure and a homology orientation; `shift` and `sign` compare those of the result of an
operation with those of its factors. -/
structure TorusSystem where
  /-- The pieces. -/
  Piece : Type u
  /-- Their first homology. -/
  H : Piece → Type v
  [addCommGroupH : ∀ E, AddCommGroup (H E)]
  /-- The classes which vanish on no boundary torus. -/
  IsAdmissible : ∀ E, (H E →+ ℤ) → Prop
  /-- Ways in which the second piece is a filling of one torus of the first. -/
  Filling : Piece → Piece → Type w
  /-- The map on homology of a filling. -/
  fillIncl : ∀ {E M}, Filling E M → (H E →+ H M)
  /-- The core of the solid torus of a filling. -/
  core : ∀ {E M}, Filling E M → H M
  /-- The comparison of the base Euler structures of a filling. -/
  fillShift : ∀ {E M}, Filling E M → H M
  /-- The comparison of the homology orientations of a filling. -/
  fillSign : ∀ {E M}, Filling E M → ℤˣ
  /-- A class is admissible before filling if and only if it is so afterwards and does not
  vanish on the core. -/
  isAdmissible_fill : ∀ {E M} (f : Filling E M) (α : H M →+ ℤ),
    IsAdmissible E (α.comp (fillIncl f)) ↔ IsAdmissible M α ∧ α (core f) ≠ 0
  /-- Ways in which the third piece is glued from the first two along tori. -/
  Gluing : Piece → Piece → Piece → Type w
  /-- The map on homology of the first factor. -/
  incl₁ : ∀ {E₁ E₂ M}, Gluing E₁ E₂ M → (H E₁ →+ H M)
  /-- The map on homology of the second factor. -/
  incl₂ : ∀ {E₁ E₂ M}, Gluing E₁ E₂ M → (H E₂ →+ H M)
  /-- The comparison of the base Euler structures of a gluing. -/
  glueShift : ∀ {E₁ E₂ M}, Gluing E₁ E₂ M → H M
  /-- The comparison of the homology orientations of a gluing. -/
  glueSign : ∀ {E₁ E₂ M}, Gluing E₁ E₂ M → ℤˣ
  /-- A class admissible on both factors is admissible on the glued piece. -/
  isAdmissible_glue : ∀ {E₁ E₂ M} (f : Gluing E₁ E₂ M) (α : H M →+ ℤ),
    IsAdmissible E₁ (α.comp (incl₁ f)) → IsAdmissible E₂ (α.comp (incl₂ f)) → IsAdmissible M α

attribute [local instance] TorusSystem.addCommGroupH

/-- Series on the pieces of a torus system which obey the filling and gluing rules. -/
structure Valuation (𝒯 : TorusSystem.{u, v, w}) where
  /-- The series of a piece for a class. -/
  series : ∀ E, (𝒯.H E →+ ℤ) → 𝒯.H E → ℤ
  /-- For an admissible class there are finitely many terms below each level. -/
  isFiniteBelow : ∀ {E α}, 𝒯.IsAdmissible E α → IsFiniteBelow α (series E α)
  /-- The series is the same for two classes joined by a segment of admissible classes. -/
  series_eq : ∀ {E α β},
    (∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → 𝒯.IsAdmissible E (m • α + n • β)) →
      series E α = series E β
  /-- Filling multiplies the series by `(core - 1)⁻¹`. -/
  mapSeries_fillIncl : ∀ {E M} (f : 𝒯.Filling E M) (α : 𝒯.H M →+ ℤ),
    𝒯.IsAdmissible E (α.comp (𝒯.fillIncl f)) →
      mapSeries (𝒯.fillIncl f) (series E (α.comp (𝒯.fillIncl f))) =
        seriesAction (single (𝒯.fillShift f) (𝒯.fillSign f : ℤ) * (single (𝒯.core f) 1 - 1))
          (series M α)
  /-- Gluing multiplies the series. -/
  series_glue : ∀ {E₁ E₂ M} (f : 𝒯.Gluing E₁ E₂ M) (α : 𝒯.H M →+ ℤ),
    𝒯.IsAdmissible E₁ (α.comp (𝒯.incl₁ f)) → 𝒯.IsAdmissible E₂ (α.comp (𝒯.incl₂ f)) →
      series M α = seriesAction (single (𝒯.glueShift f) (𝒯.glueSign f : ℤ))
        (mapSeries ((𝒯.incl₁ f).coprod (𝒯.incl₂ f))
          (prodSeries (series E₁ (α.comp (𝒯.incl₁ f))) (series E₂ (α.comp (𝒯.incl₂ f)))))

namespace Valuation

variable {𝒯 : TorusSystem.{u, v, w}} (J τ : Valuation 𝒯) {G : Type*} [AddCommGroup G]

/-- The series of two valuations agree along `π : H₁(E) → G` at the level `ψ`: they have the
same push-forward. -/
def AgreeAlong (E : 𝒯.Piece) (π : 𝒯.H E →+ G) (ψ : G →+ ℤ) : Prop :=
  mapSeries π (J.series E (ψ.comp π)) = mapSeries π (τ.series E (ψ.comp π))

variable {J τ} {E E₁ E₂ M : 𝒯.Piece} {ψ : G →+ ℤ}

/-- The push-forward of the series is finite below. -/
theorem isFiniteBelow_mapSeries {π : 𝒯.H E →+ G} (h : 𝒯.IsAdmissible E (ψ.comp π)) :
    IsFiniteBelow ψ (mapSeries π (J.series E (ψ.comp π))) :=
  IsFiniteBelow.mapSeries (π := π) (ψ := ψ) (J.isFiniteBelow h)

/-- Agreement passes to every further push-forward through which the level factors. -/
theorem AgreeAlong.map {G' : Type*} [AddCommGroup G'] {π : 𝒯.H E →+ G} {ρ : G →+ G'}
    {ψ : G' →+ ℤ} (hadm : 𝒯.IsAdmissible E (ψ.comp (ρ.comp π)))
    (h : J.AgreeAlong τ E π (ψ.comp ρ)) : J.AgreeAlong τ E (ρ.comp π) ψ := by
  have key : ∀ V : Valuation 𝒯,
      mapSeries ρ (mapSeries π (V.series E (ψ.comp (ρ.comp π)))) =
        mapSeries (ρ.comp π) (V.series E (ψ.comp (ρ.comp π))) := fun V =>
    mapSeries_comp fun c =>
      (V.isFiniteBelow hadm).finite_fibre_of_factor (π := ρ.comp π) (ψ := ψ) c
  unfold AgreeAlong at h ⊢
  rw [← key J, ← key τ]
  exact congrArg (mapSeries ρ) h

/-- The push-forward of the series before filling is `± shift (core - 1)` times that after. -/
theorem mapSeries_comp_fillIncl (f : 𝒯.Filling E M) (π : 𝒯.H M →+ G)
    (h : 𝒯.IsAdmissible E (ψ.comp (π.comp (𝒯.fillIncl f)))) :
    mapSeries (π.comp (𝒯.fillIncl f)) (J.series E (ψ.comp (π.comp (𝒯.fillIncl f)))) =
      seriesAction (single (π (𝒯.fillShift f)) (𝒯.fillSign f : ℤ) *
          (single (π (𝒯.core f)) 1 - 1))
        (mapSeries π (J.series M (ψ.comp π))) := by
  have h' : 𝒯.IsAdmissible E ((ψ.comp π).comp (𝒯.fillIncl f)) := h
  have hM := ((𝒯.isAdmissible_fill f _).1 h').1
  have hfill := congrArg (mapSeries π) (J.mapSeries_fillIncl f (ψ.comp π) h')
  rw [AddMonoidHom.comp_assoc, mapSeries_comp (π := 𝒯.fillIncl f) (ρ := π) fun c =>
    (J.isFiniteBelow h).finite_fibre_of_factor (π := π.comp (𝒯.fillIncl f)) (ψ := ψ) c,
    mapSeries_seriesAction (ψ := ψ) (J.isFiniteBelow hM)] at hfill
  refine Eq.trans hfill ?_
  simp [← mapDomainRingHom_apply, map_mul, map_sub, mapDomainRingHom]

/-- **Filling**: two valuations agree along `π` on the filled piece if and only if they do so
before filling. -/
theorem agreeAlong_fill_iff (f : 𝒯.Filling E M) (π : 𝒯.H M →+ G)
    (h : 𝒯.IsAdmissible E (ψ.comp (π.comp (𝒯.fillIncl f)))) :
    J.AgreeAlong τ E (π.comp (𝒯.fillIncl f)) ψ ↔ J.AgreeAlong τ M π ψ := by
  rw [AgreeAlong, AgreeAlong, mapSeries_comp_fillIncl f π h, mapSeries_comp_fillIncl f π h]
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  obtain ⟨hM, hcore⟩ := (𝒯.isAdmissible_fill f (ψ.comp π)).1 h
  simp only [map_mul, Module.End.mul_apply] at he
  refine eq_of_seriesAction_prod_eq (φ := ψ) (Finset.univ : Finset (Fin 1))
    (g := fun _ => π (𝒯.core f)) (fun _ _ => hcore) (isFiniteBelow_mapSeries hM)
    (isFiniteBelow_mapSeries hM) ?_
  rw [Fin.prod_univ_one]
  funext b
  have hb := congrFun he (b + π (𝒯.fillShift f))
  rw [seriesAction_single, seriesAction_single, add_sub_cancel_right] at hb
  exact mul_left_cancel₀ (Units.ne_zero _) hb

/-- The push-forward of the series of a glued piece is the product of those of its factors. -/
theorem mapSeries_series_glue (f : 𝒯.Gluing E₁ E₂ M) (π : 𝒯.H M →+ G)
    (h₁ : 𝒯.IsAdmissible E₁ (ψ.comp (π.comp (𝒯.incl₁ f))))
    (h₂ : 𝒯.IsAdmissible E₂ (ψ.comp (π.comp (𝒯.incl₂ f)))) :
    mapSeries π (J.series M (ψ.comp π)) =
      seriesAction (single (π (𝒯.glueShift f)) (𝒯.glueSign f : ℤ))
        (mapSeries (fun p : G × G => p.1 + p.2)
          (prodSeries
            (mapSeries (π.comp (𝒯.incl₁ f)) (J.series E₁ (ψ.comp (π.comp (𝒯.incl₁ f)))))
            (mapSeries (π.comp (𝒯.incl₂ f))
              (J.series E₂ (ψ.comp (π.comp (𝒯.incl₂ f))))))) := by
  have hg := J.series_glue f (ψ.comp π) h₁ h₂
  rw [AddMonoidHom.comp_assoc, AddMonoidHom.comp_assoc] at hg
  have hfin : IsFiniteBelow (fun p => ψ (π (((𝒯.incl₁ f).coprod (𝒯.incl₂ f)) p)))
      (prodSeries (J.series E₁ (ψ.comp (π.comp (𝒯.incl₁ f))))
        (J.series E₂ (ψ.comp (π.comp (𝒯.incl₂ f))))) := by
    simpa [map_add] using (J.isFiniteBelow h₁).prodSeries (J.isFiniteBelow h₂)
  rw [hg, mapSeries_seriesAction (ψ := ψ)
    (IsFiniteBelow.mapSeries (ψ := ψ.comp π) hfin), mapDomain_single,
    mapSeries_mapSeries_coprod (ψ := ψ) (J.isFiniteBelow h₁) (J.isFiniteBelow h₂)]

/-- **Gluing**: valuations which agree on both factors agree on the glued piece. -/
theorem agreeAlong_glue (f : 𝒯.Gluing E₁ E₂ M) (π : 𝒯.H M →+ G)
    (h₁ : 𝒯.IsAdmissible E₁ (ψ.comp (π.comp (𝒯.incl₁ f))))
    (h₂ : 𝒯.IsAdmissible E₂ (ψ.comp (π.comp (𝒯.incl₂ f))))
    (e₁ : J.AgreeAlong τ E₁ (π.comp (𝒯.incl₁ f)) ψ)
    (e₂ : J.AgreeAlong τ E₂ (π.comp (𝒯.incl₂ f)) ψ) : J.AgreeAlong τ M π ψ := by
  rw [AgreeAlong, mapSeries_series_glue f π h₁ h₂, mapSeries_series_glue f π h₁ h₂, e₁, e₂]

/-- **Cancellation**: valuations which agree on a glued piece and on its second factor, whose
series has non-zero image in `ℤ`, agree on the first factor. -/
theorem agreeAlong_of_glue (f : 𝒯.Gluing E₁ E₂ M) (π : 𝒯.H M →+ ℤ)
    (h₁ : 𝒯.IsAdmissible E₁ (π.comp (𝒯.incl₁ f)))
    (h₂ : 𝒯.IsAdmissible E₂ (π.comp (𝒯.incl₂ f)))
    (hne : mapSeries (π.comp (𝒯.incl₂ f)) (τ.series E₂ (π.comp (𝒯.incl₂ f))) ≠ 0)
    (e₂ : J.AgreeAlong τ E₂ (π.comp (𝒯.incl₂ f)) (AddMonoidHom.id ℤ))
    (e : J.AgreeAlong τ M π (AddMonoidHom.id ℤ)) :
    J.AgreeAlong τ E₁ (π.comp (𝒯.incl₁ f)) (AddMonoidHom.id ℤ) := by
  unfold AgreeAlong at e e₂ ⊢
  rw [mapSeries_series_glue f π h₁ h₂, mapSeries_series_glue f π h₁ h₂, e₂] at e
  simp only [AddMonoidHom.id_comp] at e ⊢
  set A := mapSeries (π.comp (𝒯.incl₁ f)) (J.series E₁ (π.comp (𝒯.incl₁ f))) with hA
  set A' := mapSeries (π.comp (𝒯.incl₁ f)) (τ.series E₁ (π.comp (𝒯.incl₁ f))) with hA'
  set B := mapSeries (π.comp (𝒯.incl₂ f)) (τ.series E₂ (π.comp (𝒯.incl₂ f))) with hB
  have hfA : IsFiniteBelow id A := isFiniteBelow_mapSeries (ψ := AddMonoidHom.id ℤ) h₁
  have hfA' : IsFiniteBelow id A' := isFiniteBelow_mapSeries (ψ := AddMonoidHom.id ℤ) h₁
  have hfB : IsFiniteBelow id B := isFiniteBelow_mapSeries (ψ := AddMonoidHom.id ℤ) h₂
  refine sub_eq_zero.1 (eq_zero_of_mapSeries_prodSeries_eq_zero (hfA.sub hfA') hfB hne ?_)
  rw [prodSeries_sub_left, mapSeries_sub
    (fun c => (hfA.prodSeries hfB).finite_fibre_of_factor
      (π := fun p : ℤ × ℤ => p.1 + p.2) (ψ := id) c)
    (fun c => (hfA'.prodSeries hfB).finite_fibre_of_factor
      (π := fun p : ℤ × ℤ => p.1 + p.2) (ψ := id) c), sub_eq_zero]
  funext b
  have hb := congrFun e (b + π (𝒯.glueShift f))
  rw [seriesAction_single, seriesAction_single, add_sub_cancel_right] at hb
  exact mul_left_cancel₀ (Units.ne_zero _) hb

end Valuation

end SeibergWitten.TorsionSide

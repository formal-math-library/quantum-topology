import Canon.Other.Proofs.Lemmas.Knot.Drawing.Examples
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HomologyUpToSign
import Canon.Other.Proofs.Lemmas.LinkHomology.TwoKnotReduction

/-!
# Maps of closed surfaces from maps in `Kob/±h`

The map of a closed surface on the homology of the empty diagram is its map on homology read in
each bidegree, so such maps exist, and are determined up to sign once formal maps are invariant
up to homotopy and sign.

## Main results

* `LinkHomology.exists_isEmptyLinkMap`, `LinkHomology.isEmptyLinkMap_eq_or_neg`,
  `LinkHomology.exists_twoKnotInvariant_of_formalMaps`.
-/

noncomputable section

open scoped DirectSum

namespace Canon.LinkHomology

open KnotExample LinkCobordism

variable {S : LinkCobordism (Link.unlink 0) (Link.unlink 0)}

/-- A map of a closed surface carries each bidegree by the map on homology of the
representation. -/
theorem IsEmptyLinkMap.apply_of {J : S.Representation} {f : _} (hf : J.IsEmptyLinkMap ℤ f)
    {θ : _} (hθ : J.IsHomologyMap ℤ (circlesDrawing 0) (circlesDrawing 0) θ) (i j : ℤ)
    (x : khovanovHomology ℤ (LinkDiagram.circles 0) i j) :
    f (DirectSum.of (fun p : ℤ × ℤ => khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2)
        (i, j) x) =
      DirectSum.of (fun p : ℤ × ℤ => khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2)
        (i, j + eulerCharacteristic S.carrier) (θ i j x) := by
  obtain ⟨e₀, e₁, φ, hφ, hf⟩ := hf
  rw [J.degree_eq_eulerCharacteristic] at hf
  let H : ℤ × ℤ → Type := fun p => khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2
  let θ' : ∀ i j, khovanovHomology ℤ (LinkDiagram.circles 0) i j →ₗ[ℤ]
      khovanovHomology ℤ (LinkDiagram.circles 0) i (j + eulerCharacteristic S.carrier) :=
    fun i j => AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
      (fun y => f (DirectSum.of H (i, j) y) (i, j + eulerCharacteristic S.carrier))
      fun y z => by rw [map_add, map_add]; rfl
  have hθ' : J.IsHomologyMap ℤ (circlesDrawing 0) (circlesDrawing 0) θ' := by
    refine ⟨e₀, e₁, φ, ⟨fun c => c.elim0, fun k => k.elim0⟩,
      ⟨fun c => c.elim0, fun k => k.elim0⟩,
      hφ, fun i j v => ?_⟩
    obtain ⟨w, hw, hfw⟩ := hf i j v
    refine ⟨w, hw, ?_⟩
    show f (DirectSum.of H (i, j) _) (i, j + eulerCharacteristic S.carrier) = _
    rw [hfw]
    exact DirectSum.of_eq_same _ _
  rw [hθ.eq hθ']
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, -, hfw⟩ := hf i j v
  show _ = DirectSum.of H _ (f (DirectSum.of H (i, j) _) (i, j + eulerCharacteristic S.carrier))
  rw [hfw, DirectSum.of_eq_same]

/-- Every closed surface has a representation with a map of the homology of the empty diagram. -/
theorem exists_isEmptyLinkMap (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) :
    ∃ (J : S.Representation) (f : _), J.IsEmptyLinkMap ℤ f := by
  obtain ⟨T, hST, ⟨K⟩⟩ := S.exists_isotopic_movie (circlesDrawing 0) (circlesDrawing 0)
  let J : S.Representation := ⟨T, hST, _, _, _, _, K⟩
  obtain ⟨-, -, -, θ, e₀, e₁, φ, -, -, hφ, h⟩ :=
    J.exists_maps (R := ℤ) (V₀ := circlesDrawing 0) (V₁ := circlesDrawing 0)
  let H : ℤ × ℤ → Type := fun p => khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2
  refine ⟨J, DirectSum.toAddMonoid fun p => (DirectSum.of H
    (p.1, p.2 + eulerCharacteristic S.carrier)).comp (θ p.1 p.2).toAddMonoidHom,
    e₀, e₁, φ, hφ, ?_⟩
  rw [J.degree_eq_eulerCharacteristic]
  intro i j v
  obtain ⟨w, hw, hθ⟩ := h i j v
  refine ⟨w, hw, ?_⟩
  rw [DirectSum.toAddMonoid_of]
  exact congrArg (DirectSum.of H (i, j + eulerCharacteristic S.carrier)) hθ

/-- Any two maps of one closed surface agree up to sign. -/
theorem isEmptyLinkMap_eq_or_neg (hmap : FormalMapsExist) (hiso : FormalMapsInvariant)
    (J J' : S.Representation) {f f' : _} (hf : J.IsEmptyLinkMap ℤ f)
    (hf' : J'.IsEmptyLinkMap ℤ f') : f = f' ∨ f = (-1 : ℤ) • f' := by
  obtain ⟨-, -, -, θ, hθ⟩ :=
    J.exists_maps (R := ℤ) (V₀ := circlesDrawing 0) (V₁ := circlesDrawing 0)
  obtain ⟨-, -, -, θ', hθ'⟩ :=
    J'.exists_maps (R := ℤ) (V₀ := circlesDrawing 0) (V₁ := circlesDrawing 0)
  obtain ⟨ε, hε, h⟩ := exists_sign_homologyMap hmap hiso _ _ J' J hθ' hθ
  rcases hε with rfl | rfl
  · refine .inl (DirectSum.addHom_ext fun ⟨i, j⟩ x => ?_)
    rw [IsEmptyLinkMap.apply_of hf hθ, IsEmptyLinkMap.apply_of hf' hθ', h]
    simp
  · refine .inr (DirectSum.addHom_ext fun ⟨i, j⟩ x => ?_)
    rw [AddMonoidHom.smul_apply, IsEmptyLinkMap.apply_of hf hθ, IsEmptyLinkMap.apply_of hf' hθ', h]
    exact (DirectSum.lof ℤ (ℤ × ℤ) (fun p : ℤ × ℤ =>
      khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2)
        (i, j + eulerCharacteristic S.carrier)).map_smul
        (-1) (θ' i j x)

/-- The invariant of 2-knots exists once formal maps are invariant up to homotopy and sign. -/
theorem exists_twoKnotInvariant_of_formalMaps (hmap : FormalMapsExist)
    (hiso : FormalMapsInvariant) :
    Nonempty ((⨁ p : ℤ × ℤ, khovanovHomology ℤ (LinkDiagram.circles 0) p.1 p.2) ≃+ ℤ) ∧
      (∀ S : LinkCobordism (Link.unlink 0) (Link.unlink 0),
        ∃ (J : S.Representation) (f : _), J.IsEmptyLinkMap ℤ f) ∧
      (∀ (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) (J J' : S.Representation)
        (f f' : _), J.IsEmptyLinkMap ℤ f → J'.IsEmptyLinkMap ℤ f' →
          f = f' ∨ f = (-1 : ℤ) • f') ∧
      ∃ N : LinkCobordism (Link.unlink 0) (Link.unlink 0) → ℕ,
        (∀ (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) (J : S.Representation) (f : _),
          J.IsEmptyLinkMap ℤ f →
            (∃! m : ℤ, f = m • AddMonoidHom.id _) ∧
              ∀ m : ℤ, f = m • AddMonoidHom.id _ → m.natAbs = N S) ∧
          ∀ S T, S.IsIsotopicRelBoundary T → N S = N T :=
  have hsign := fun (S : LinkCobordism (Link.unlink 0) (Link.unlink 0)) (J J' : S.Representation)
    (f f' : _) (hf : J.IsEmptyLinkMap ℤ f) (hf' : J'.IsEmptyLinkMap ℤ f') =>
      isEmptyLinkMap_eq_or_neg hmap hiso J J' hf hf'
  have h := exists_natAbs_invariant_of_maps exists_isEmptyLinkMap hsign
  ⟨h.1, exists_isEmptyLinkMap, hsign, h.2⟩

end Canon.LinkHomology

end

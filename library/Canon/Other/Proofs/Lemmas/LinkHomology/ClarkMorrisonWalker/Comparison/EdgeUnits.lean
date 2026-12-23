import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CompositeScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SquareZero
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.FormalComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.CubeGauge

/-!
# Isomorphisms of states that carry edges to multiples of edges

Let isomorphisms at the states carry each formal edge to a unit times a disoriented one. In both
cubes the squares anticommute, so these units agree around each square if only zero kills the
composites, and they are ratios of units at the states: rescaled by these, the isomorphisms are a
comparison of the two complexes. In the same way chain maps supported at copies of states that
are proportional state by state are proportional.

## Main results

* `ClarkMorrisonWalker.exists_formalComparison_of_edges`;
* `ClarkMorrisonWalker.mapEntry_eq_smul_of_edges`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive] [G.Linear R]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}

/-- The two ways round a square of the disoriented cube anticommute. -/
theorem edgeMap_square {B : Finset (Fin D.numCrossings)} {a c : Fin D.numCrossings} (ha : a ∉ B)
    (hc : c ∉ B) (hac : a ≠ c) :
    edgeMap ω D B (insert c B) ≫ edgeMap ω D (insert c B) (insert c (insert a B)) =
      -(edgeMap ω D B (insert a B) ≫ edgeMap ω D (insert a B) (insert c (insert a B)) :
        StateHom R ω B (insert c (insert a B))) := by
  have hedge : ∀ {C : Finset (Fin D.numCrossings)} {x}, x ∉ C → IsEdge C (insert x C) :=
    fun hx => ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩
  rw [edgeMap_comp_edgeMap (hedge hc) (Finset.insert_comm a c B ▸ hedge (by simp [hac, ha])),
    edgeMap_comp_edgeMap (hedge ha) (hedge (by simp [hac.symm, hc])), ← neg_smul, ← Int.cast_neg,
    ← edgeSign_mul_edgeSign hc ha hac.symm, Finset.insert_comm a c B]

omit [Functor.Linear R G] in
/-- Isomorphisms of states that carry edges to unit multiples of edges become a comparison after
a rescaling, which may be one at a chosen state. -/
theorem exists_formalComparison_of_edges
    (P : ∀ B : Finset (Fin D.numCrossings), G.obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω))
    (hP : ∀ B, (P B).hom ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _)
    (hP' : ∀ B, (P B).inv ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _)
    (hedge : ∀ (B : Finset (Fin D.numCrossings)) (a : Fin D.numCrossings), a ∉ B →
      ∃ v : Rˣ, G.map (edgeEntry R hD B (insert a B)) ≫
      (P (insert a B)).hom = (v : R) • ((P B).hom ≫ edgeMap ω D B (insert a B)))
    (hsquare : ∀ (B : Finset (Fin D.numCrossings)) (a c : Fin D.numCrossings),
      a ∉ B → c ∉ B → a < c → ∀ r : R,
      r • G.map (edgeEntry R hD B (insert a B) ≫
        edgeEntry R hD (insert a B) (insert c (insert a B))) = 0 → r = 0)
    (O : Finset (Fin D.numCrossings)) :
    ∃ κ : FormalComparison G hD, (κ.iso O).hom = (P O).hom ∧
      ∀ B, ∃ w : Rˣ, (κ.iso B).hom = (w : R) • (P B).hom := by
  classical
  choose! v hv using hedge
  have hpath : ∀ (B M T : Finset (Fin D.numCrossings)) (s t : Rˣ),
      G.map (edgeEntry R hD B M) ≫ (P M).hom = (s : R) • ((P B).hom ≫ edgeMap ω D B M) →
      G.map (edgeEntry R hD M T) ≫ (P T).hom = (t : R) • ((P M).hom ≫ edgeMap ω D M T) →
      G.map (edgeEntry R hD B M ≫ edgeEntry R hD M T) ≫ (P T).hom =
        ((s * t : Rˣ) : R) • ((P B).hom ≫ (edgeMap ω D B M ≫ edgeMap ω D M T)) := by
    intro B M T s t hs ht
    rw [G.map_comp, Category.assoc, ht, Linear.comp_smul, ← Category.assoc, hs, Linear.smul_comp,
      smul_smul, Category.assoc, Units.val_mul, mul_comm]
  have hface : ∀ B a c, a ∉ B → c ∉ B → a < c →
      v B a * v (insert a B) c = v B c * v (insert c B) a := by
    intro B a c ha hc hac
    have hc' : c ∉ insert a B := by simp [hac.ne', hc]
    have ha' : a ∉ insert c B := by simp [hac.ne, ha]
    have h₁ := hpath B (insert a B) (insert c (insert a B)) _ _ (hv B a ha) (hv (insert a B) c hc')
    have h₂ := hpath B (insert c B) (insert c (insert a B)) _ _ (hv B c hc)
      (Finset.insert_comm a c B ▸ hv (insert c B) a ha')
    have hsq : edgeEntry R hD B (insert c B) ≫ edgeEntry R hD (insert c B) (insert c (insert a B)) =
        -(edgeEntry R hD B (insert a B) ≫ edgeEntry R hD (insert a B) (insert c (insert a B)) :
          LinkHomology.StateHom R hD hD B (insert c (insert a B))) :=
      eq_neg_of_add_eq_zero_right (edgeEntry_square hD ha hc hac)
    have hneg := congrArg (fun z => G.map z ≫ (P (insert c (insert a B))).hom) hsq
    simp only [G.map_neg, Preadditive.neg_comp] at hneg
    have h₂' := hneg.symm.trans (h₂.trans (congrArg (fun z => _ • ((P B).hom ≫ z))
      (edgeMap_square ha hc hac.ne)))
    simp only [Preadditive.comp_neg, smul_neg, neg_inj] at h₂'
    refine Units.ext (sub_eq_zero.1 (hsquare B a c ha hc hac _ ?_))
    refine (cancel_mono (P (insert c (insert a B))).hom).1 ?_
    refine (Linear.smul_comp _ _ _ _ _ _).trans (Eq.trans ?_ Limits.zero_comp.symm)
    exact (sub_smul _ _ _).trans (sub_eq_zero.2 ((congrArg (_ • ·) h₂').trans
      ((smul_comm _ _ _).trans (congrArg (_ • ·) h₁.symm))))
  obtain ⟨μ, hμ, hstep⟩ := exists_vertex_scalars (K := WithZero Rˣ)
    (fun a B => (((v B a)⁻¹ : Rˣ) : WithZero Rˣ)) (fun _ _ _ => WithZero.coe_ne_zero)
    fun c d B hne hc hd => by
      rw [← WithZero.coe_mul, ← WithZero.coe_mul, ← mul_inv, ← mul_inv]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [hface B c d hc hd h]
      · rw [hface B d c hd hc h]
  let w : Finset (Fin D.numCrossings) → Rˣ := fun B =>
    WithZero.unzero (hμ B) / WithZero.unzero (hμ O)
  have hw : ∀ B a, a ∉ B → w (insert a B) * v B a = w B := by
    intro B a ha
    have : WithZero.unzero (hμ (insert a B)) = (v B a)⁻¹ * WithZero.unzero (hμ B) :=
      WithZero.coe_injective (by
        rw [WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero, hstep a B ha])
    simp only [w]
    rw [div_mul_eq_mul_div, this, mul_right_comm, inv_mul_cancel, one_mul]
  refine ⟨{
    iso := fun B =>
      { hom := (w B : R) • (P B).hom
        inv := (((w B)⁻¹ : Rˣ) : R) • (P B).inv
        hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
        inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul] }
    map_edge := fun B B' => ?_
    hom_mem := fun B => Submodule.smul_mem _ _ (hP B)
    inv_mem := fun B => Submodule.smul_mem _ _ (hP' B) }, ?_, fun B => ⟨w B, rfl⟩⟩
  · show G.map (edgeEntry R hD B B') ≫ ((w B' : R) • (P B').hom) =
      ((w B : R) • (P B).hom) ≫ edgeMap ω D B B'
    by_cases h : B ⋖ B'
    · obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
      refine (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (_ • ·) (hv B a ha)).trans
        ((smul_smul _ _ _).trans (Eq.trans ?_ (Linear.smul_comp _ _ _ _ _ _).symm)))
      rw [← Units.val_mul, hw B a ha]
    · have h0 : edgeMap ω D B B' = 0 := if_neg fun he => h ((Finset.covBy_iff_card_sdiff_eq_one).2
        ⟨he.1, by rw [Finset.card_sdiff_of_subset he.1, he.2]; omega⟩)
      refine ((congrArg (fun z => G.map z ≫ _) (edgeEntry_of_not_covBy (k := R) (hD := hD) h)).trans
        ?_).trans (congrArg (_ ≫ ·) h0).symm
      exact ((congrArg (· ≫ _) (G.map_zero _ _)).trans Limits.zero_comp).trans Limits.comp_zero.symm
  · show (w O : R) • (P O).hom = _
    simp [w]

/-- Of two chain maps supported at copies of states, the one whose entries are units times those
of the other is one unit times it, if only zero kills the other's composites with edges. -/
theorem mapEntry_eq_smul_of_edges {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    {φ ψ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hφ : ∀ B B', B' ≠ B.image σ → mapEntry φ B B' = 0)
    (hψ : ∀ B B', B' ≠ B.image σ → mapEntry ψ B B' = 0)
    (hu : ∀ B, ∃ u : Rˣ, mapEntry φ B (B.image σ) = (u : R) • mapEntry ψ B (B.image σ))
    (hnt : ∀ B a, a ∉ B → ∀ r : R, r • (mapEntry ψ B (B.image σ) ≫
      edgeMap ω D' (B.image σ) ((insert a B).image σ)) = 0 → r = 0)
    (O : Finset (Fin D.numCrossings)) (u : Rˣ)
    (hO : mapEntry φ O (O.image σ) = (u : R) • mapEntry ψ O (O.image σ))
    (B : Finset (Fin D.numCrossings)) :
    mapEntry φ B (B.image σ) = (u : R) • mapEntry ψ B (B.image σ) := by
  classical
  choose v₀ hv₀ using hu
  let v := Function.update v₀ O u
  have hv : ∀ B, mapEntry φ B (B.image σ) = (v B : R) • mapEntry ψ B (B.image σ) := fun B => by
    by_cases h : B = O
    · subst h
      simpa [v] using hO
    · simpa [v, h] using hv₀ B
  have hsum : ∀ (χ : disorientedComplex D h ⟶ disorientedComplex D' h'),
      (∀ B B', B' ≠ B.image σ → mapEntry χ B B' = 0) → ∀ B C : Finset (Fin D.numCrossings),
        mapEntry χ B (B.image σ) ≫ edgeMap ω D' (B.image σ) (C.image σ) =
          edgeMap ω D B C ≫ mapEntry χ C (C.image σ) := by
    intro χ hχ B C
    refine Eq.trans ?_ ((sum_mapEntry_comp_edgeMap χ B (C.image σ)).trans ?_)
    · exact (Finset.sum_eq_single
        (f := fun B' => mapEntry χ B B' ≫ edgeMap ω D' B' (C.image σ)) (B.image σ)
        (fun B' _ hB' => by rw [hχ B B' hB', Limits.zero_comp])
        (fun hn => absurd (Finset.mem_univ _) hn)).symm
    · refine Finset.sum_eq_single C (fun A _ hA => ?_) (fun hn => absurd (Finset.mem_univ _) hn)
      rw [hχ A _ fun e => hA (Finset.image_injective σ.injective e).symm, Limits.comp_zero]
  have hstep : ∀ B a, a ∉ B → v (insert a B) = v B := fun B a ha => by
    have hf := hsum φ hφ B (insert a B)
    rw [hv, hv, Linear.smul_comp, Linear.comp_smul, ← hsum ψ hψ B (insert a B)] at hf
    exact (Units.ext (sub_eq_zero.1 (hnt B a ha _
      ((sub_smul _ _ _).trans (sub_eq_zero.2 hf))))).symm
  have hconst : ∀ B, v B = v ∅ := fun B => by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih => rw [hstep B a ha, ih]
  rw [hv B, hconst B, ← hconst O]
  simp [v]

end Canon.ClarkMorrisonWalker

end

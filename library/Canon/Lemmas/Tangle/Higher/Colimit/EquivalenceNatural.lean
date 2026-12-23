import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceSimplex

/-!
# The moved family of tangles is natural in the simplex

Moving a thin family of tangles commutes with the pullback along the maps of extended simplices.

## Main results

* `HigherTangle.Bridge.movedTang_spatial`: the pullback of the moved family.
-/

open ProjectionPath

namespace HigherTangle.Bridge

open HigherBord

variable {M k l l' q : ℕ} {K : Fin (M + k) → ℕ} (f : Fin (l' + 1) → Fin (l + 1))

/-- A pulled back thin family is thin. -/
theorem IsThin.spatial {σ : TangSimplex 0 M k K l} (h : IsThin σ q) : IsThin (σ.spatial f) q where
  point x hx i hi := h.point (Total.map f x) hx i hi
  compl x τ v i hi := h.compl ⟨Total.map f x.1, x.2⟩ τ v i hi

variable (σ : TangSimplex 0 M k K l)

/-- The complements of the planes of a pulled back family. -/
theorem complPath_spatial (x : (σ.spatial f).M) (τ : unitInterval) :
    (σ.spatial f).complPath x τ = σ.complPath ⟨Total.map f x.1, x.2⟩ τ :=
  rfl

/-- The centres of a pulled back family. -/
theorem centre_spatial (x : Total 0 (M + k) l') :
    centre (σ.spatial f) x = centre σ (Total.map f x) := by
  by_cases h : x ∈ (σ.spatial f).M
  · obtain ⟨cx, hcx, -⟩ := (σ.spatial f).existsUnique_piece h
    rw [centre_eq hcx, centre_eq (σ := σ) (c := cx) hcx]
  · rw [centre, centre, dif_neg h, dif_neg (show ¬ Total.map f x ∈ σ.M from h)]

/-- The moved points of a pulled back family lie over the moved points. -/
theorem movedPoint_spatial (c : Fin (l + 1) → ℝ) (x : Total 0 (M + k) l') :
    Total.map f (movedPoint q (σ.spatial f) (c ∘ f) x) = movedPoint q σ c (Total.map f x) := by
  have e : movedHead q (σ.spatial f) (c ∘ f) (headTotal x) =
      movedHead q σ c (headTotal (Total.map f x)) := by
    simp only [movedHead, joinTotal_headTotal, centre_spatial]
    rw [show (headTotal (Total.map f x)).2.2 = ExtSimplex.map f (headTotal x).2.2 from rfl,
      moveTime_map]
    rfl
  rw [movedPoint, movedPoint, e]
  rfl

/-- The moved frames of a pulled back family. -/
theorem simplexFrame_spatial (hkq : k ≤ q) (hqM : q ≤ M) (c : Fin (l + 1) → ℝ)
    (x : (σ.spatial f).M) (τ : unitInterval) :
    simplexFrame hkq hqM (σ.spatial f) (c ∘ f) x τ =
      simplexFrame hkq hqM σ c ⟨Total.map f x.1, x.2⟩ τ := by
  simp only [simplexFrame, movedFrame]
  rw [show (Total.map f x.1).2.2 = ExtSimplex.map f x.1.2.2 from rfl, moveTime_map, frameTime_map]
  rfl

variable {σ} (h : IsThin σ q) (c : Fin (l + 1) → ℝ) (hkq : k ≤ q) (hqM : q ≤ M)
  (hK : ∀ i : Fin M, q ≤ (i : ℕ) → K (Fin.castAdd k i) = 1)

/-- **The pullback of the moved family is the moved family of the pullback.** -/
theorem movedTang_spatial :
    movedTang (h.spatial f) (c ∘ f) hkq hqM hK = (movedTang h c hkq hqM hK).spatial f := by
  have hI : (movedTang (h.spatial f) (c ∘ f) hkq hqM hK).I =
      fun i => (movedIntervals σ c i).spatial f := by
    funext i
    rw [movedTang_I]
    induction i using Fin.addCases with
    | left i =>
      rw [movedIntervals_castAdd, movedIntervals_castAdd, IntSimplex.conv_spatial]
      rfl
    | right j =>
      rw [movedIntervals_natAdd, movedIntervals_natAdd]
      rfl
  have hM : (movedTang (h.spatial f) (c ∘ f) hkq hqM hK).M =
      Total.map f ⁻¹' (movedTang h c hkq hqM hK).M := by
    rw [movedTang_M, movedTang_M]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Total.map f x, hx, (movedPoint_spatial f σ c x).symm⟩
    · rintro ⟨x', hx', he⟩
      have hs : x'.2.2 = ExtSimplex.map f y.2.2 := congrArg (fun z => z.2.2) he
      have hxe : Total.map f ((x'.1, x'.2.1, y.2.2) : Total 0 (M + k) l') = x' :=
        Prod.ext rfl (Prod.ext rfl hs.symm)
      refine ⟨(x'.1, x'.2.1, y.2.2), ?_, ?_⟩
      · exact (show Total.map f _ ∈ σ.M from hxe.symm ▸ hx')
      · have e := movedPoint_spatial (q := q) f σ c (x'.1, x'.2.1, y.2.2)
        rw [hxe, he] at e
        exact Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg (fun z => z.2.1) e :) rfl)
  refine ext_complPath (PBordSimplex.ext hI hM) fun y hy τ => ?_
  obtain ⟨x, hx, hxy⟩ := (movedTang_M (h.spatial f) (c ∘ f) hkq hqM hK).subset y.2
  rw [complPath_movedTang (h.spatial f) (c ∘ f) hkq hqM hK ⟨x, hx⟩ y hxy.symm,
    simplexFrame_spatial]
  have e : Total.map f y.1 = movedPoint q σ c (Total.map f x) :=
    (congrArg (Total.map f) hxy.symm).trans (movedPoint_spatial f σ c x)
  rw [complPath_spatial f (movedTang h c hkq hqM hK) ⟨y.1, hy⟩ τ]
  exact (complPath_movedTang h c hkq hqM hK ⟨Total.map f x, hx⟩ ⟨Total.map f y.1, hy⟩ e τ).symm

end HigherTangle.Bridge

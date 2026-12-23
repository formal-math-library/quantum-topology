import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.SatakeTheory.ExtensionByZero.OpenAdjunction
import Canon.Lemmas.SatakeTheory.ExtensionByZero.CoordinateLine

/-!
# Extension by zero from a closed point

The sections of the extension by zero from a closed point over an open that contains it are the
stalk there. At the origin of the affine line over `ℚ` there are germs that are not those of
functions on the line.

## Main results

* `LanglandsStatement.exists_sections_equiv_stalk`
* `LanglandsStatement.subsingleton_extendByZero_of_disjoint`
* `LanglandsStatement.exists_forall_stalkGerm_ne`: a function near the origin of the line that does
  not extend to it.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {N : SheafOfModules.{u} R} {W : Opens X} {p : X}

/-- A section with zero germs is zero. -/
theorem eq_zero_of_stalkGerm_eq_zero {s : N.val.obj (op W)}
    (h : ∀ x (hx : x ∈ W), stalkGerm N W x hx s = 0) : s = 0 :=
  TopCat.Presheaf.section_ext ((toTopSheaf R).obj N) W _ _ fun x hx =>
    (h x hx).trans (map_zero (stalkGerm N W x hx)).symm

/-- The sections of a sheaf whose stalks vanish outside a closed point are its stalk there. -/
theorem bijective_stalkGerm_of_isZero (hp : IsClosed {p}) (hW : p ∈ W)
    (h : ∀ x, x ≠ p → IsZero ((stalkAb R x).obj N)) :
    Function.Bijective (stalkGerm N W p hW) := by
  have h0 : ∀ x, x ≠ p → ∀ t : (stalkAb R x).obj N, t = 0 := fun x hx t =>
    (AddCommGrpCat.subsingleton_of_isZero (h x hx)).elim _ _
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => eq_zero_of_stalkGerm_eq_zero fun x hx => ?_,
    fun t => ?_⟩
  · by_cases hxp : x = p
    · subst hxp
      exact hs
    · exact h0 x hxp _
  · obtain ⟨V, hV, s, rfl⟩ := exists_stalkGerm_eq t
    let V' : Opens X := W ⊓ ⟨{p}ᶜ, hp.isOpen_compl⟩
    have hz : restrictSection N (inf_le_inf_right V inf_le_left : V' ⊓ V ≤ W ⊓ V)
        (restrictSection N inf_le_right s) = 0 :=
      eq_zero_of_stalkGerm_eq_zero fun x hx => h0 x hx.1.2 _
    obtain ⟨s', -, hs'⟩ := exists_mem_supportedIn_restrictSection_eq
      (restrictSection N (inf_le_right : W ⊓ V ≤ V) s) fun x hx hxV =>
        ⟨V', inf_le_left, ⟨hx, fun hxp : x = p => hxV (hxp ▸ hV)⟩, hz⟩
    refine ⟨s', ?_⟩
    have h1 := TopCat.Presheaf.germ_res_apply N.val.presheaf
      (homOfLE (inf_le_left : W ⊓ V ≤ W)) p ⟨hW, hV⟩ s'
    have h2 := TopCat.Presheaf.germ_res_apply N.val.presheaf
      (homOfLE (inf_le_right : W ⊓ V ≤ V)) p ⟨hW, hV⟩ s
    exact h1.symm.trans ((congrArg _ hs').trans h2)

/-- The sections of the extension by zero from a closed point are the stalk, and restriction to the
point is the germ. -/
theorem exists_sections_equiv_stalk (hp : IsClosed {p}) (hW : p ∈ W) (M : SheafOfModules.{u} R) :
    ∃ e : ((extendByZero hp.isLocallyClosed).obj M).val.obj (op W) ≃+ (stalkAb R p).obj M,
      ∀ s : M.val.obj (op W), e ((restrictToClosed M hp).val.app (op W) s) =
        stalkGerm M W p hW s := by
  let i := stalkExtendByZeroIso hp.isLocallyClosed M rfl
  let g := stalkGerm ((extendByZero hp.isLocallyClosed).obj M) W p hW
  have hg : Function.Bijective g := bijective_stalkGerm_of_isZero hp hW fun x hx =>
    isZero_stalkAb_extendByZero hp.isLocallyClosed M hx
  refine ⟨(AddEquiv.ofBijective g hg).trans i.addCommGroupIsoToAddEquiv, fun s => ?_⟩
  refine (congrArg i.hom (stalkAb_map_stalkGerm (restrictToClosed M hp) W p hW s).symm).trans ?_
  exact ConcreteCategory.congr_hom (restrictToClosed_stalk hp rfl) (stalkGerm M W p hW s)

/-- The extension by zero has no sections over an open that avoids the subset. -/
theorem subsingleton_extendByZero_of_disjoint {Z : Set X} (hZ : IsLocallyClosed Z)
    (hW : Disjoint (W : Set X) Z) (M : SheafOfModules.{u} R) :
    Subsingleton (((extendByZero hZ).obj M).val.obj (op W)) :=
  subsingleton_of_forall_eq 0 fun _ => eq_zero_of_stalkGerm_eq_zero fun _ hx =>
    (AddCommGrpCat.subsingleton_of_isZero
      (isZero_stalkAb_extendByZero hZ M (Set.disjoint_left.1 hW hx))).elim _ _

open AlgebraicGeometry Polynomial in
/-- Some function near the origin of the line is not the germ of one on the line. -/
theorem exists_forall_stalkGerm_ne :
    ∃ t : (stalkAb _ coordinateOrigin).obj coordinateLineUnit,
      ∀ s, stalkGerm coordinateLineUnit ⊤ coordinateOrigin trivial s ≠ t := by
  let f : Γ(coordinateLine, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).inv (1 + Polynomial.X)
  let V := coordinateLine.basicOpen f
  have h0V : coordinateOrigin ∈ V := by
    have h : V = PrimeSpectrum.basicOpen (1 + Polynomial.X : ℚ[X]) := basicOpen_eq_of_affine _
    rw [h]
    intro h1
    have h2 : (1 : ℚ[X]) ∈ Ideal.span {(Polynomial.X : ℚ[X])} :=
      ((Ideal.add_mem_iff_left _ (Ideal.mem_span_singleton_self _)).1 h1)
    exact (Ideal.span_singleton_prime X_ne_zero).2 prime_X |>.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have hu : IsUnit (coordinateLine.presheaf.map (homOfLE le_top : V ⟶ ⊤).op f) :=
    coordinateLine.toRingedSpace.isUnit_res_basicOpen f
  obtain ⟨u, hu⟩ := hu
  refine ⟨stalkGerm coordinateLineUnit V coordinateOrigin h0V (↑u⁻¹ : Γ(coordinateLine, V)),
    fun g hg => ?_⟩
  obtain ⟨W, h0W, i, j, e⟩ := TopCat.Presheaf.germ_eq coordinateLineUnit.val.presheaf
    (U := ⊤) (V := V) coordinateOrigin trivial h0V g (↑u⁻¹ : Γ(coordinateLine, V)) hg
  let W : coordinateLine.Opens := W
  have : Nonempty W := ⟨⟨_, h0W⟩⟩
  let g : Γ(coordinateLine, ⊤) := g
  have e : coordinateLine.presheaf.map i.op g =
    coordinateLine.presheaf.map j.op (↑u⁻¹ : Γ(coordinateLine, V)) := e
  have h1 : f * g = 1 := by
    refine map_injective_of_isIntegral coordinateLine i ?_
    have h3 : coordinateLine.presheaf.map i.op f = coordinateLine.presheaf.map j.op ↑u := by
      rw [hu]
      exact ConcreteCategory.congr_hom
        (coordinateLine.presheaf.map_comp (homOfLE le_top).op j.op) f
    rw [map_mul, map_one, e, h3, ← map_mul, Units.mul_inv, map_one]
  have h2 : IsUnit (1 + Polynomial.X : ℚ[X]) := by
    have h3 := (IsUnit.of_mul_eq_one g h1).map (Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).hom.hom
    have h4 : (Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).hom f = 1 + Polynomial.X :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of ℚ[X])).inv_hom_id _
    rwa [← h4]
  have h3 := natDegree_eq_zero_of_isUnit h2
  rw [add_comm, ← C_1, natDegree_X_add_C] at h3
  exact one_ne_zero h3

end LanglandsStatement

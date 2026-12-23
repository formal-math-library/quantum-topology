/-
Shapiro's lemma as bijectivity of the map induced by the inclusion of a point.
-/
import Canon.Lemmas.StableMappingClass.Stability.Conjugation
import Mathlib.RepresentationTheory.Rep.Res

/-!
# Shapiro's lemma for transitive actions

Let `G` act transitively on `X` and let `e : L →* G` be injective with range the stabiliser of a
point `x`.  The map of homology induced by `e` and `a ↦ (x ↦ a)`, from `H_n(L, A)` to
`H_n(G, X →₀ A)`, is bijective for every representation `A` of `G` and every `n`.
-/

open CategoryTheory Limits groupHomology Finsupp

noncomputable section

namespace StableMappingClass.GroupStability

variable {k G L : Type} [CommRing k] [Group G] [Group L] (e : L →* G) {X : Type} [MulAction G X]

/-- The map of permutation modules of a map of coefficients. -/
def permMap {A B : Rep.{0} k G} (f : A ⟶ B) (X : Type) [MulAction G X] :
    permRep A X ⟶ permRep B X :=
  Rep.ofHom ⟨mapRange.linearMap f.hom.toLinearMap, fun g => lhom_ext fun x a => by
    simp [Rep.hom_comm_apply f g a]⟩

/-- The permutation modules of a short exact sequence form a short exact sequence. -/
theorem permMap_shortExact {S : ShortComplex (Rep.{0} k G)} (hS : S.ShortExact) (X : Type)
    [MulAction G X] :
    (ShortComplex.mk (permMap S.f X) (permMap S.g X) (by
      ext x a
      have h0 : S.g.hom (S.f.hom a) = 0 := congrArg (fun f => f.hom a) S.zero
      simp [permMap, h0])).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep k G) (ModuleCat k))).1 ?_
    have h : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap :=
      (hS.exact.map (forget₂ (Rep k G) (ModuleCat k))).moduleCat_range_eq_ker
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    have hi : LinearMap.ker S.f.hom.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.2 ((Rep.mono_iff_injective S.f).1 inferInstance)
    change LinearMap.range (mapRange.linearMap (α := X) S.f.hom.toLinearMap) =
      LinearMap.ker (mapRange.linearMap (α := X) S.g.hom.toLinearMap)
    rw [range_mapRange_linearMap S.f.hom.toLinearMap hi, ker_mapRange, h]
  · exact (Rep.mono_iff_injective _).2
      (mapRange_injective _ (map_zero _) ((Rep.mono_iff_injective S.f).1 inferInstance))
  · exact (Rep.epi_iff_surjective _).2
      (mapRange_surjective _ (map_zero _) ((Rep.epi_iff_surjective S.g).1 inferInstance))

/-- The inclusion of the coefficients at a point fixed by the image of `e`. -/
def pointHom {x : X} (hx : ∀ l, e l • x = x) (A : Rep.{0} k G) :
    Rep.res e A ⟶ Rep.res e (permRep A X) :=
  Rep.ofHom ⟨lsingle x, fun l => LinearMap.ext fun a => by
    change single x (A.ρ (e l) a) = permRepresentation A X (e l) (single x a)
    rw [permRepresentation_single, hx]⟩

/-- The inclusion at a point commutes with maps of coefficients. -/
theorem pointHom_naturality {x : X} (hx : ∀ l, e l • x = x) {A B : Rep.{0} k G} (f : A ⟶ B) :
    pointHom e hx A ≫ (Rep.resFunctor e).map (permMap f X) =
      (Rep.resFunctor e).map f ≫ pointHom e hx B := by
  ext a : 3
  exact mapRange_single (f := f.hom) (hf := map_zero _)

/-- The permutation module of a free module has no homology in positive degrees. -/
theorem isZero_permRep_free (V : Rep.{0} k G) (X : Type) [MulAction G X] (n : ℕ) :
    IsZero (groupHomology (permRep (permRep V G) X) (n + 1)) := by
  refine (isZero_groupHomology_permRep (A := V) (X := X × G) (q := Prod.snd) (fun _ _ => rfl)
    n).of_iso ((functor k G (n + 1)).mapIso (Rep.mkIso (Representation.Equiv.mk
      (curryLinearEquiv k).symm fun g => lhom_ext fun x v => ?_)))
  induction v using Finsupp.induction_linear with
  | zero => erw [single_zero, map_zero]
  | add v w hv hw => erw [single_add, map_add, map_add, hv, hw]
  | single h a =>
    change Finsupp.uncurry (permRepresentation (permRep V G) X g (single x (single h a))) =
      permRepresentation V (X × G) g (Finsupp.uncurry (single x (single h a)))
    rw [uncurry_single, permRepresentation_single, permRepresentation_single]
    erw [permRepresentation_single, uncurry_single]
    rfl

/-- A free module stays without homology in positive degrees over a group mapped injectively. -/
theorem isZero_res_free (he : Function.Injective e) (V : Rep.{0} k G) (n : ℕ) :
    IsZero (groupHomology (Rep.res e (permRep V G)) (n + 1)) := by
  let : MulAction L G := MulAction.compHom G e
  let c : G → G := fun g => (Quotient.mk'' g : Quotient (QuotientGroup.rightRel e.range)).out
  have hc : ∀ g, g * (c g)⁻¹ ∈ e.range := fun g =>
    QuotientGroup.rightRel_apply.1 (Quotient.eq''.1 (Quotient.out_eq _))
  have hc' : ∀ l g, c (e l * g) = c g := fun l g =>
    congrArg Quotient.out (Quotient.eq''.2 (QuotientGroup.rightRel_apply.2
      ⟨l⁻¹, by simp⟩))
  let q : G → L := fun g => (hc g).choose
  have hq : ∀ (l : L) g, q (l • g) = l * q g := fun l g => he (by
    change e (hc (e l * g)).choose = _
    rw [map_mul, (hc _).choose_spec, (hc g).choose_spec, hc', mul_assoc])
  refine (isZero_groupHomology_permRep (A := Rep.res e V) hq n).of_iso
    ((functor k L (n + 1)).mapIso (Rep.mkIso (Representation.Equiv.mk
      (LinearEquiv.refl k (G →₀ V)) fun l => lhom_ext fun g a => ?_)))
  simp [MulAction.compHom_smul_def]

variable {e}

/-- The degree zero case of Shapiro's lemma. -/
theorem bijective_map_pointHom_zero {x : X} (hx : ∀ l, e l • x = x)
    (hrange : ∀ g, g • x = x → g ∈ e.range) (htrans : ∀ y : X, ∃ g : G, g • x = y)
    (A : Rep.{0} k G) : Function.Bijective (map e (pointHom e hx A) 0) := by
  choose s hs using htrans
  let r : (X →₀ A) →ₗ[k] (Rep.res e A).ρ.Coinvariants :=
    lsum (R := k) k fun y => Representation.Coinvariants.mk (Rep.res e A).ρ ∘ₗ A.ρ (s y)⁻¹
  have hr : ∀ y (a : A), r (single y a) =
      Representation.Coinvariants.mk (Rep.res e A).ρ (A.ρ (s y)⁻¹ a) := fun y a =>
    lsum_single _ _ _ _
  have hinv : ∀ g, r ∘ₗ permRepresentation A X g = r := fun g => lhom_ext fun y a => by
    obtain ⟨l, hl⟩ := hrange ((s (g • y))⁻¹ * g * s y) (by
      rw [mul_smul, mul_smul, hs, inv_smul_eq_iff, hs])
    rw [LinearMap.comp_apply, permRepresentation_single, hr, hr]
    refine Eq.trans (congrArg _ ?_) (Representation.Coinvariants.mk_self_apply _ l _)
    change _ = A.ρ (e l) (A.ρ (s y)⁻¹ a)
    rw [hl]
    simp [mul_assoc]
  let r' : (permRep A X).ρ.Coinvariants →ₗ[k] (Rep.res e A).ρ.Coinvariants :=
    Representation.Coinvariants.lift (permRep A X).ρ r hinv
  constructor
  · intro u v
    induction u using H0_induction_on with | h a => ?_
    induction v using H0_induction_on with | h b => ?_
    intro h
    rw [H0π_comp_map_apply, H0π_comp_map_apply] at h
    have h' := congrArg (fun z => r' ((H0Iso (permRep A X)).hom z)) h
    erw [H0π_comp_H0Iso_hom_apply, H0π_comp_H0Iso_hom_apply] at h'
    have key : ∀ c : A, r' ((Rep.coinvariantsMk k G).app (permRep A X) (single x c)) =
        Representation.Coinvariants.mk (Rep.res e A).ρ c := fun c => by
      refine (Representation.Coinvariants.lift_mk _ _ _ _).trans ((hr x c).trans ?_)
      obtain ⟨l, hl⟩ := hrange (s x)⁻¹ (by rw [inv_smul_eq_iff, hs])
      rw [← hl]
      exact Representation.Coinvariants.mk_self_apply (Rep.res e A).ρ l c
    refine (ModuleCat.mono_iff_injective (H0Iso (Rep.res e A)).hom).1 inferInstance ?_
    rw [H0π_comp_H0Iso_hom_apply, H0π_comp_H0Iso_hom_apply]
    exact (key a).symm.trans (h'.trans (key b))
  · intro w
    induction w using H0_induction_on with | h v => ?_
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add v v' hv hv' =>
      obtain ⟨u, hu⟩ := hv
      obtain ⟨u', hu'⟩ := hv'
      refine ⟨u + u', ?_⟩
      rw [map_add, hu, hu']
      exact (map_add (H0π (permRep A X)).hom v v').symm
    | single y a =>
      refine ⟨H0π (Rep.res e A) (A.ρ (s y)⁻¹ a), ?_⟩
      rw [H0π_comp_map_apply]
      refine (ModuleCat.mono_iff_injective (H0Iso (permRep A X)).hom).1 inferInstance ?_
      rw [H0π_comp_H0Iso_hom_apply, H0π_comp_H0Iso_hom_apply]
      refine (Representation.Coinvariants.mk_self_apply (permRep A X).ρ (s y) _).symm.trans ?_
      refine congrArg _ ?_
      change permRepresentation A X (s y) (single x (A.ρ (s y)⁻¹ a)) = single y a
      simp [hs]

/-- **Shapiro's lemma**: the inclusion of a point with stabiliser the image of `L` induces a
bijection of homology in every degree. -/
theorem bijective_map_pointHom (he : Function.Injective e) {x : X} (hx : ∀ l, e l • x = x)
    (hrange : ∀ g, g • x = x → g ∈ e.range) (htrans : ∀ y : X, ∃ g : G, g • x = y) :
    ∀ (n : ℕ) (A : Rep.{0} k G), Function.Bijective (map e (pointHom e hx A) n) := by
  intro n
  induction n with
  | zero => exact bijective_map_pointHom_zero hx hrange htrans
  | succ n ih =>
    intro A
    exact bijective_map_succ e
      ((Rep.shortExact_res e).2 (coverSequence_shortExact A))
      (permMap_shortExact (coverSequence_shortExact A) X) _ _ _
      (pointHom_naturality e hx (coverSequence A).f)
      (pointHom_naturality e hx (coverSequence A).g) n
      (isZero_res_free e he (Rep.trivial k G A) n)
      (isZero_permRep_free (Rep.trivial k G A) X n) (ih _) (ih _).1

end StableMappingClass.GroupStability

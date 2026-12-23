/-
The Euler classes on the bundle of threefold covers.
-/
import Canon.Lemmas.StableMappingClass.Kappa.CoverGroups
import Canon.Lemmas.StableMappingClass.Kappa.PointedCocycle

/-!
# The Euler classes of the bundle of covers

On the bundle of the threefold covers the Euler class upstairs less the pull-back of the Euler
class downstairs is a coboundary on the surface with boundary, as the cover keeps linking numbers,
and has the value `2` on the fibre: the cover is branched at one point with multiplicity three.

## Main definitions and results

* `StableMappingClass.Kappa.coverInclude`: the cover on the universal extensions.
* `StableMappingClass.Kappa.exists_coverChains`: boundary chains of the bundle of covers.
* `StableMappingClass.Kappa.exists_coverEuler`: the cocycles and their values.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass.BoundaryChains

variable {k : Type u} [CommRing k] {E U C G F : Type u} [Group E] [Group U] [Group C] [Group G]
  [Group F] {pU : U →* G} {pC : C →* G} {r : U →* E} {j : C →* U} {s : G →* E}

/-- The value on the fibre of a cocycle with a potential on the group of the fibre. -/
theorem pullCochain_transfer_potential (B : BoundaryChains k pU pC j)
    (hpU : Function.Surjective pU)
    (hvanU : Limits.IsZero (groupHomology (Rep.trivial k pU.ker k) 2))
    (hvanG : Limits.IsZero (groupHomology (Rep.trivial k (MonoidHom.id G).ker k) 2))
    {ι : F →* U} (hι : ∀ a, pU (ι a) = 1) {w : F} (hw : w ∈ commutator F) {c : C}
    (hc : pC c = 1) (hjc : j c = ι w)
    (hB : ∀ x, (B.loop 0).hom (gen k x) = single ![c] (.single 1 1))
    (f : cocycles (Rep.trivial k E k) 2) (hf : iCocycles (Rep.trivial k E k) 2 f ![1, 1] = 0)
    (V : F → k) (hV : ∀ a b,
      iCocycles (Rep.trivial k E k) 2 f ![r (ι a), r (ι b)] = V b - V (a * b) + V a)
    (x : Fin 0 → G) :
    pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 f) x = V w := by
  rw [BoundaryChains.transfer, pow_zero, one_smul, pullCochain_sub,
    pullCochain_comp_inducedBarMap, pullCochain_comp_inducedBarMap, Pi.sub_apply]
  obtain ⟨b, hb, hbV⟩ := exists_filling_eval hι
    (e := fun y => iCocycles (Rep.trivial k E k) 2 f (r ∘ y)) (q := V) (fun a b => by
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (hV a b)
      fin_cases i <;> rfl) hw
  have h1 : pullCochain (B.fill 0) (fun y => iCocycles (Rep.trivial k E k) 2 f (r ∘ y)) x =
      V w := by
    refine (evalChain_eq_of_boundary hpU hvanU (d_comp_iCocycles r f) ?_).trans hbV
    refine Eq.trans ?_ hb.symm
    refine (congrArg (fun φ : Rep.free k G (Fin 0 → G) ⟶ Rep.free k G (Fin 1 → U) =>
      φ.hom (gen k x)) B.fill_zero).trans ?_
    change (inducedBarMap k j 1).hom ((B.loop 0).hom (gen k x)) = _
    rw [hB, inducedBarMap_single, ← hjc]
    congr 1
    funext i
    fin_cases i
    rfl
  have h2 : pullCochain (B.cone 0) (fun y => iCocycles (Rep.trivial k E k) 2 f (s ∘ y)) x = 0 := by
    refine (evalChain_eq_of_boundary (p := MonoidHom.id G) Function.surjective_id hvanG
      (d_comp_iCocycles s f) (b' := single ![1, 1] (.single 1 1)) ?_).trans ?_
    · refine (congrArg (fun φ : Rep.free k G (Fin 0 → G) ⟶ Rep.free k G (Fin 1 → G) =>
        φ.hom (gen k x)) B.cone_zero).trans ?_
      change (inducedBarMap k pC 1).hom ((B.loop 0).hom (gen k x)) = _
      rw [hB, inducedBarMap_single, inducedBarD_pair,
        show (⇑pC ∘ ![c] : Fin 1 → G) = ![1] by funext i; fin_cases i; exact hc]
      simp
    · rw [evalChain_single, one_mul]
      refine Eq.trans (congrArg _ (funext fun i => ?_)) hf
      fin_cases i <;> exact map_one s
  rw [h1, h2, sub_zero]

/-- The pull-backs of two cocycles to the closed surface, with a potential of their difference
on the surface with boundary, and their values on the fibre. -/
theorem exists_pullbackValues {M P P' : Type u} [Group M] [Group P] [Group P']
    (B : BoundaryChains k pU pC j)
    (hpU : Function.Surjective pU)
    (hvanU : Limits.IsZero (groupHomology (Rep.trivial k pU.ker k) 2))
    (hvanG : Limits.IsZero (groupHomology (Rep.trivial k (MonoidHom.id G).ker k) 2))
    {ι : F →* U} (hι : ∀ a, pU (ι a) = 1) {w : F} (hw : w ∈ commutator F) {c : C}
    (hc : pC c = 1) (hjc : j c = ι w)
    (hB : ∀ x, (B.loop 0).hom (gen k x) = single ![c] (.single 1 1))
    {q : M →* U} (hq : Function.Surjective q) {φ : E →* P} {θ : M → P}
    (hφ : ∀ y, φ (r (q y)) = θ y) {φ' : E →* P'} {θ' : M → P'} (hφ' : ∀ y, φ' (r (q y)) = θ' y)
    {z : cocycles (Rep.trivial k P k) 2} {z' : cocycles (Rep.trivial k P' k) 2}
    (hz : iCocycles (Rep.trivial k P k) 2 z ![1, 1] = 0)
    (hz' : iCocycles (Rep.trivial k P' k) 2 z' ![1, 1] = 0) (h : U → k)
    (hh : ∀ a b, iCocycles (Rep.trivial k P k) 2 z ![θ a, θ b] -
      iCocycles (Rep.trivial k P' k) 2 z' ![θ' a, θ' b] = h (q b) - h (q a * q b) + h (q a))
    {σ : F → M} (hσ : ∀ a, ι a = q (σ a)) (V V' : F → k)
    (hV : ∀ a b, iCocycles (Rep.trivial k P k) 2 z ![θ (σ a), θ (σ b)] = V b - V (a * b) + V a)
    (hV' : ∀ a b,
      iCocycles (Rep.trivial k P' k) 2 z' ![θ' (σ a), θ' (σ b)] = V' b - V' (a * b) + V' a)
    {v v' d : k} (hv : V w = v) (hv' : V' w = v') (hd : v - v' = d) :
    ∃ (y y' : cocycles (Rep.trivial k E k) 2) (h₁ : (Fin 1 → U) → k),
      π _ 2 y = groupCohomology.map (A := Rep.trivial k P k) (B := Rep.trivial k E k) φ (𝟙 _) 2
        (π _ 2 z) ∧
      π _ 2 y' = groupCohomology.map (A := Rep.trivial k P' k) (B := Rep.trivial k E k) φ' (𝟙 _) 2
        (π _ 2 z') ∧
      inhomogeneousCochains.d (Rep.trivial k U k) 1 h₁ =
        (fun x => iCocycles (Rep.trivial k E k) 2 (y - y') (r ∘ x)) ∧
      ∀ x : Fin 0 → G,
        pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 y) x = v ∧
        pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 y') x = v' ∧
        pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 (y - y')) x = d := by
  have pair : ∀ {α β : Type u} (f : α → β) (a b : α), f ∘ ![a, b] = ![f a, f b] := fun f a b => by
    funext i
    fin_cases i <;> rfl
  obtain ⟨y, hy, hyx⟩ := map_π φ z
  obtain ⟨y', hy', hyx'⟩ := map_π φ' z'
  refine ⟨y, y', fun x => h (x 0), hy.symm, hy'.symm, funext fun x => ?_, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := hq (x 0)
    obtain ⟨b, hb⟩ := hq (x 1)
    refine (d_one_apply h x).trans ?_
    rw [← ha, ← hb, ← hh, map_sub, Pi.sub_apply, hyx, hyx',
      show (r : U → E) ∘ x = ![r (q a), r (q b)] by
        funext i; fin_cases i <;> simp [ha, hb], pair, pair, hφ, hφ, hφ', hφ']
  · have e := B.pullCochain_transfer_potential (s := s) hpU hvanU hvanG hι hw hc hjc hB y
      (by rw [hyx, pair, map_one, hz]) V
      (fun a b => by rw [hyx, pair, hσ, hσ, hφ, hφ, hV]) x
    have e' := B.pullCochain_transfer_potential (s := s) hpU hvanU hvanG hι hw hc hjc hB y'
      (by rw [hyx', pair, map_one, hz']) V'
      (fun a b => by rw [hyx', pair, hσ, hσ, hφ', hφ', hV']) x
    rw [hv] at e
    rw [hv'] at e'
    refine ⟨e, e', ?_⟩
    have e2 := congrFun (pullCochain_fun_add (B.transfer r s 0)
      (iCocycles (Rep.trivial k E k) 2 (y - y')) (iCocycles (Rep.trivial k E k) 2 y')) x
    rw [Pi.add_apply, e', ← map_add, sub_add_cancel, e] at e2
    rw [← hd, e2, add_sub_cancel_right]

end StableMappingClass.BoundaryChains

namespace StableMappingClass.Kappa

variable {m : ℕ}

variable (m) in
/-- The cover on the extensions by the free groups. -/
def coverInclude : FreeOver (coverRestrict m) →* FreeBundle (m + 1) :=
  SemidirectProduct.map (coverHom m) (coverStabilizer m).subtype fun θ =>
    MonoidHom.ext fun v => coverHom_coverRestrict θ v

variable (m) in
/-- The projection of the surface with boundary is onto. -/
theorem surjective_coverSurfaceProj : Function.Surjective (coverSurfaceProj m) := fun y => by
  obtain ⟨θ, rfl⟩ := MonoidHom.rangeRestrict_surjective _ y
  exact ⟨coverLoop m θ, rfl⟩

/-- The projection of the bundle of covers on the surface with boundary. -/
theorem rightHom_comp_coverClosed (hT : Closing.TwistKernel (m + 1)) :
    SemidirectProduct.rightHom.comp (coverClosed hT) = coverSurfaceProj m :=
  QuotientGroup.monoidHom_ext _ rfl

/-- The map upstairs on the surface with boundary. -/
theorem pointMap_coverClosed (hT : Closing.TwistKernel (m + 1))
    (hT' : Closing.TwistKernel (coverGenus m)) (x : FreeOver (coverRestrict m)) :
    pointMap hT' (coverAction hT) (coverClosed hT (QuotientGroup.mk' _ x)) =
      bundlePointed hT' (toFreeBundle (coverRestrict m) x) := by
  rw [← pointMap_toClosed]
  refine DFunLike.congr_fun (SemidirectProduct.hom_ext
    (f := (pointMap hT' (coverAction hT)).comp ((coverClosed hT).comp (QuotientGroup.mk' _)))
    (g := (pointMap hT' (closedAction (coverRestrict m))).comp (toClosed (coverRestrict m)))
    ?_ ?_) x <;> refine MonoidHom.ext fun y => ?_
  · simp [coverClosed, toClosed]
  · simp [coverClosed, toClosed]

/-- The map downstairs on the surface with boundary. -/
theorem coverDown_coverClosed (hT : Closing.TwistKernel (m + 1))
    (x : FreeOver (coverRestrict m)) :
    coverDown hT (coverClosed hT (QuotientGroup.mk' _ x)) =
      bundlePointed hT (coverInclude m x) := by
  refine DFunLike.congr_fun (SemidirectProduct.hom_ext
    (f := (coverDown hT).comp ((coverClosed hT).comp (QuotientGroup.mk' _)))
    (g := (bundlePointed hT).comp (coverInclude m))
    ?_ ?_) x <;> refine MonoidHom.ext fun y => ?_
  · simp [coverClosed, coverDown, coverInclude, bundlePointed, idBundle, toClosed,
      coverClosedHom_mk]
  · simp [coverClosed, coverDown, coverInclude, bundlePointed, idBundle, toClosed]

/-- **Boundary chains of the bundle of covers exist.** -/
theorem exists_coverChains (hT : Closing.TwistKernel (m + 1)) (hm : 1 ≤ m) :
    ∃ B : BoundaryChains ℚ (coverSurfaceProj m) (coverProj m) (coverLoop m),
      ∀ x, (B.loop 0).hom (gen ℚ x) = single ![coverTwist m] (.single 1 1) := by
  have hj : (coverSurfaceProj m).comp (coverLoop m) = coverProj m := MonoidHom.ext fun _ => rfl
  obtain ⟨b, hb, -⟩ := exists_filling_eval (k := ℚ) (p := coverSurfaceProj m)
    (ι := (QuotientGroup.mk' _).comp SemidirectProduct.inl)
    (fun _ => map_one (coverProj m)) (e := 0) (q := 0) (fun _ _ => by simp)
    (surfaceRelator_mem_commutator (coverGenus m))
  exact exists_boundaryChains (surjective_coverSurfaceProj m)
    (fun i hi => isZero_groupHomology_ker_coverSurfaceProj hT hm hi)
    (fun i hi => isZero_groupHomology_ker_id _ hi) (MonoidHom.rangeRestrict_surjective _)
    (fun i hi => isZero_groupHomology_ker_coverProj hT hm hi) hj (coverProj_coverTwist m)
    (fun e => Subgroup.mem_center_iff.1 (coverTwist_mem_center m) e)
    ⟨b, hb.trans (by rw [coverLoop_coverTwist]; rfl)⟩

/-- An additive function on a group kills its commutators. -/
theorem eq_zero_of_mem_commutator {F : Type} [Group F] (f : F → ℚ)
    (h : ∀ a b, f (a * b) = f a + f b) {w : F} (hw : w ∈ commutator F) : f w = 0 := by
  let φ : F →* Multiplicative ℚ :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a)) fun a b =>
      congrArg Multiplicative.ofAdd (h a b)
  exact congrArg Multiplicative.toAdd
    (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker φ hw))

/-- A function invariant under an element passes to the quotient by it. -/
theorem exists_quotient_eq {M : Type} [Group M] (k : M) [(Subgroup.zpowers k).Normal] (D : M → ℚ)
    (h : ∀ y, D (y * k) = D y) :
    ∃ hh : M ⧸ Subgroup.zpowers k → ℚ, ∀ y, hh (QuotientGroup.mk' _ y) = D y := by
  have hD : ∀ (n : ℤ) y, D (y * k ^ n) = D y := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro y; rw [zpow_add_one, ← mul_assoc, h, ih]
    | pred n ih =>
      intro y
      rw [← h (y * k ^ (-(n : ℤ) - 1)), mul_assoc, ← zpow_add_one, sub_add_cancel, ih]
  refine ⟨fun u => D (Quotient.out u), fun y => ?_⟩
  obtain ⟨⟨-, n, rfl⟩, hn⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers k) y
  exact (congrArg D hn).trans (hD n y)

/-- The difference of the primitives at the boundary word. -/
theorem coverPotential_sub_eq {Vu : FreeGroup (Fin (coverGenus m) ⊕ Fin (coverGenus m)) → ℚ}
    {Ψu : FreeBundle (coverGenus m) → ℚ} {Vd : FreeGroup (Fin (m + 1) ⊕ Fin (m + 1)) → ℚ}
    {Ψd : FreeBundle (m + 1) → ℚ}
    (hu : ∀ a b, Vu b - Vu (a * b) + Vu a = Ψu (SemidirectProduct.inl a * SemidirectProduct.inl b) -
      Ψu (SemidirectProduct.inl a) - Ψu (SemidirectProduct.inl b) -
        (linkingCochain (SemidirectProduct.inl a : FreeBundle (coverGenus m))
          (SemidirectProduct.inl b) : ℤ))
    (hd : ∀ a b, Vd b - Vd (a * b) + Vd a = Ψd (SemidirectProduct.inl a * SemidirectProduct.inl b) -
      Ψd (SemidirectProduct.inl a) - Ψd (SemidirectProduct.inl b) -
        (linkingCochain (SemidirectProduct.inl a : FreeBundle (m + 1))
          (SemidirectProduct.inl b) : ℤ))
    (hu' : Vu (surfaceRelator (coverGenus m)) = 2 * (coverGenus m : ℚ) - 2)
    (hd' : Vd (surfaceRelator (m + 1) ^ 3) = 3 * (2 * ((m + 1 : ℕ) : ℚ) - 2)) :
    Ψd (SemidirectProduct.inl (surfaceRelator (m + 1) ^ 3)) -
      Ψu (SemidirectProduct.inl (surfaceRelator (coverGenus m))) = 2 := by
  have h := eq_zero_of_mem_commutator (fun a => Vd (coverHom m a) +
      Ψd (SemidirectProduct.inl (coverHom m a)) - (Vu a + Ψu (SemidirectProduct.inl a)))
      (fun a b => ?_) (surfaceRelator_mem_commutator (coverGenus m))
  · rw [coverHom_surfaceRelator, hu', hd'] at h
    push_cast [coverGenus] at h
    linarith
  have e2 := hd (coverHom m a) (coverHom m b)
  have e3 : linkingCochain (SemidirectProduct.inl (coverHom m a) : FreeBundle (m + 1))
      (SemidirectProduct.inl (coverHom m b)) =
      linkingCochain (SemidirectProduct.inl a : FreeBundle (coverGenus m))
        (SemidirectProduct.inl b) := by
    simp only [linkingCochain, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      OneMemClass.coe_one, MulAut.one_apply]
    rw [← map_mul, ← map_one (coverHom m), linking_coverHom]
  rw [e3] at e2
  have e1 := hu a b
  simp only [map_mul] at e1 e2 ⊢
  linarith

/-- An element that is one in a quotient goes to one. -/
theorem eq_one_of_map_eq {U E' P : Type} [Group U] [Group E'] [Group P] (f : E' →* P) (r : U →* E')
    {u : U} (hu : u = 1) {p : P} (h : f (r u) = p) : p = 1 := by
  rw [← h, hu, map_one, map_one]

/-- The cover keeps the linking cochain. -/
theorem linkingCochain_coverInclude (y y' : FreeOver (coverRestrict m)) :
    linkingCochain (coverInclude m y) (coverInclude m y') =
      linkingCochain (toFreeBundle (coverRestrict m) y) (toFreeBundle (coverRestrict m) y') := by
  simp only [linkingCochain, coverInclude, toFreeBundle_left, toFreeBundle_right,
    SemidirectProduct.map_left, SemidirectProduct.map_right, Subgroup.subtype_apply]
  rw [← coverHom_coverRestrict, ← map_mul, ← map_one (coverHom m), linking_coverHom]

/-- The difference of the primitives at the key vanishes. -/
theorem coverPotential_key_eq_zero {Ψu : FreeBundle (coverGenus m) → ℚ}
    {Ψd : FreeBundle (m + 1) → ℚ} {D : FreeOver (coverRestrict m) → ℚ}
    (hD : ∀ y, D y = Ψd (coverInclude m y) - Ψu (toFreeBundle (coverRestrict m) y))
    (h2 : Ψd (SemidirectProduct.inl (surfaceRelator (m + 1) ^ 3)) -
      Ψu (SemidirectProduct.inl (surfaceRelator (coverGenus m))) = 2)
    (huT : ∀ n : ℕ, Ψu (SemidirectProduct.inr (wordTwist (coverGenus m) ^ n)) = n)
    (hdT : ∀ n : ℕ, Ψd (SemidirectProduct.inr (wordTwist (m + 1) ^ n)) = n)
    (hshift : ∀ y, D (y * coverKey m) = D y + D (coverKey m)) : D (coverKey m) = 0 := by
  have h := hshift (SemidirectProduct.inl (surfaceRelator (coverGenus m)))
  have e : SemidirectProduct.inl (surfaceRelator (coverGenus m)) * coverKey m =
      SemidirectProduct.inr (coverTwist m) := by
    refine SemidirectProduct.ext ?_ ?_ <;> simp [coverKey]
  have e1 : coverInclude m (SemidirectProduct.inl (surfaceRelator (coverGenus m))) =
      SemidirectProduct.inl (surfaceRelator (m + 1) ^ 3) := by
    refine SemidirectProduct.ext ?_ ?_ <;> simp [coverInclude, coverHom_surfaceRelator]
  have e2 : coverInclude m (SemidirectProduct.inr (coverTwist m)) =
      SemidirectProduct.inr (wordTwist (m + 1) ^ 3) := by
    refine SemidirectProduct.ext ?_ ?_ <;> simp [coverInclude, coverTwist]
  have e3 : toFreeBundle (coverRestrict m) (SemidirectProduct.inl
      (surfaceRelator (coverGenus m))) = SemidirectProduct.inl (surfaceRelator (coverGenus m)) :=
    SemidirectProduct.ext rfl (map_one _)
  have e4 : toFreeBundle (coverRestrict m) (SemidirectProduct.inr (coverTwist m)) =
      SemidirectProduct.inr (wordTwist (coverGenus m) ^ 1) := by
    rw [pow_one]
    exact SemidirectProduct.ext rfl coverRestrict_coverTwist
  rw [e, hD (SemidirectProduct.inr (coverTwist m)),
    hD (SemidirectProduct.inl (surfaceRelator (coverGenus m))), e1, e2, e3, e4, huT, hdT] at h
  push_cast at h
  linarith

/-- **The primitive on the surface with boundary**: the difference of the primitives upstairs
and downstairs, at classes of pairs. -/
theorem exists_coverPotential (hg : Closing.TwistKernel (m + 1))
    (hG : Closing.TwistKernel (coverGenus m))
    {fu : (Fin 2 → pointedGroup (coverGenus m)) → ℚ} {fd : (Fin 2 → pointedGroup (m + 1)) → ℚ}
    {Vu : FreeGroup (Fin (coverGenus m) ⊕ Fin (coverGenus m)) → ℚ}
    {Ψu : FreeBundle (coverGenus m) → ℚ}
    {Vd : FreeGroup (Fin (m + 1) ⊕ Fin (m + 1)) → ℚ} {Ψd : FreeBundle (m + 1) → ℚ}
    (hu1 : ∀ a, fu ![a, 1] = 0) (hd1 : ∀ a, fd ![a, 1] = 0)
    (huV : ∀ a b, fu ![bundlePointed hG (SemidirectProduct.inl a),
      bundlePointed hG (SemidirectProduct.inl b)] = Vu b - Vu (a * b) + Vu a)
    (hdV : ∀ a b, fd ![bundlePointed hg (SemidirectProduct.inl a),
      bundlePointed hg (SemidirectProduct.inl b)] = Vd b - Vd (a * b) + Vd a)
    (huR : Vu (surfaceRelator (coverGenus m)) = 2 * (coverGenus m : ℚ) - 2)
    (hdR : Vd (surfaceRelator (m + 1) ^ 3) = 3 * (2 * ((m + 1 : ℕ) : ℚ) - 2))
    (huΨ : ∀ y y', fu ![bundlePointed hG y, bundlePointed hG y'] =
      Ψu (y * y') - Ψu y - Ψu y' - (linkingCochain y y' : ℤ))
    (hdΨ : ∀ y y', fd ![bundlePointed hg y, bundlePointed hg y'] =
      Ψd (y * y') - Ψd y - Ψd y' - (linkingCochain y y' : ℤ))
    (huT : ∀ n : ℕ, Ψu (SemidirectProduct.inr (wordTwist (coverGenus m) ^ n)) = n)
    (hdT : ∀ n : ℕ, Ψd (SemidirectProduct.inr (wordTwist (m + 1) ^ n)) = n) :
    ∃ hh : CoverSurface m → ℚ, ∀ y y' : FreeOver (coverRestrict m),
      fu ![bundlePointed hG (toFreeBundle (coverRestrict m) y),
          bundlePointed hG (toFreeBundle (coverRestrict m) y')] -
        fd ![bundlePointed hg (coverInclude m y), bundlePointed hg (coverInclude m y')] =
      hh (QuotientGroup.mk' _ y') - hh (QuotientGroup.mk' _ y * QuotientGroup.mk' _ y') +
        hh (QuotientGroup.mk' _ y) := by
  let D : FreeOver (coverRestrict m) → ℚ := fun y =>
    Ψd (coverInclude m y) - Ψu (toFreeBundle (coverRestrict m) y)
  have hDd : ∀ y y', fu ![bundlePointed hG (toFreeBundle (coverRestrict m) y),
      bundlePointed hG (toFreeBundle (coverRestrict m) y')] -
        fd ![bundlePointed hg (coverInclude m y), bundlePointed hg (coverInclude m y')] =
      D y' - D (y * y') + D y := fun y y' => by
    rw [huΨ, hdΨ, linkingCochain_coverInclude]
    simp only [D, map_mul]
    ring
  have hk : QuotientGroup.mk' (Subgroup.zpowers (coverKey m)) (coverKey m) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  have hshift : ∀ y, D (y * coverKey m) = D y + D (coverKey m) := fun y => by
    have h := hDd y (coverKey m)
    rw [eq_one_of_map_eq (pointMap hG (coverAction hg)) (coverClosed hg) hk
      (pointMap_coverClosed hg hG (coverKey m)), eq_one_of_map_eq (coverDown hg) (coverClosed hg) hk
      (coverDown_coverClosed hg (coverKey m)), hu1, hd1] at h
    linear_combination h
  have hDk := coverPotential_key_eq_zero (D := D) (fun _ => rfl)
    (coverPotential_sub_eq (fun a b => (huV a b).symm.trans (huΨ _ _))
      (fun a b => (hdV a b).symm.trans (hdΨ _ _)) huR hdR) huT hdT hshift
  obtain ⟨hh, hhmk⟩ := exists_quotient_eq (coverKey m) D fun y => by rw [hshift, hDk, add_zero]
  refine ⟨hh, fun y y' => (hDd y y').trans ?_⟩
  rw [← (QuotientGroup.mk' (Subgroup.zpowers (coverKey m))).map_mul, hhmk, hhmk, hhmk]

/-- The cocycles of the two pointed groups, with their potentials and the one of their
difference. -/
theorem exists_coverData (hg : Closing.TwistKernel (m + 1))
    (hg' : Closing.TwistKernel (m + 1 + 1)) (hG : Closing.TwistKernel (coverGenus m))
    (hG' : Closing.TwistKernel (coverGenus m + 1))
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup (m + 1)) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct (m + 1)).rangeRestrict (wordTwist (m + 1)) ψ)
    {ψ' : groupCohomology (Rep.trivial ℚ (pointedGroup (coverGenus m)) ℚ) 2}
    (hψ' : IsExtensionClass (pointedAct (coverGenus m)).rangeRestrict (wordTwist (coverGenus m))
      ψ') :
    ∃ (zu : cocycles (Rep.trivial ℚ (pointedGroup (coverGenus m)) ℚ) 2)
      (zd : cocycles (Rep.trivial ℚ (pointedGroup (m + 1)) ℚ) 2)
      (Vu : FreeGroup (Fin (coverGenus m) ⊕ Fin (coverGenus m)) → ℚ)
      (Vd : FreeGroup (Fin (m + 1) ⊕ Fin (m + 1)) → ℚ) (hh : CoverSurface m → ℚ),
      π _ 2 zu = ψ' ∧ π _ 2 zd = ψ ∧
      iCocycles _ 2 zu ![1, 1] = (0 : ℚ) ∧ iCocycles _ 2 zd ![1, 1] = (0 : ℚ) ∧
      (∀ a b, iCocycles _ 2 zu ![bundlePointed hG (SemidirectProduct.inl a),
        bundlePointed hG (SemidirectProduct.inl b)] = (Vu b - Vu (a * b) + Vu a : ℚ)) ∧
      (∀ a b, iCocycles _ 2 zd ![bundlePointed hg (SemidirectProduct.inl a),
        bundlePointed hg (SemidirectProduct.inl b)] = (Vd b - Vd (a * b) + Vd a : ℚ)) ∧
      Vu (surfaceRelator (coverGenus m)) = 2 * (coverGenus m : ℚ) - 2 ∧
      Vd (surfaceRelator (m + 1) ^ 3) = 3 * (2 * ((m + 1 : ℕ) : ℚ) - 2) ∧
      ∀ y y' : FreeOver (coverRestrict m),
        iCocycles _ 2 zu ![bundlePointed hG (toFreeBundle (coverRestrict m) y),
            bundlePointed hG (toFreeBundle (coverRestrict m) y')] -
          iCocycles _ 2 zd ![bundlePointed hg (coverInclude m y),
            bundlePointed hg (coverInclude m y')] =
        (hh (QuotientGroup.mk' _ y') - hh (QuotientGroup.mk' _ y * QuotientGroup.mk' _ y') +
          hh (QuotientGroup.mk' _ y) : ℚ) := by
  obtain ⟨zu, Vu, Ψu, hzu, hu1, huV, huR, huΨ, huT⟩ := exists_pointedCocycle hG hG' hψ'
  obtain ⟨zd, Vd, Ψd, hzd, hd1, hdV, hdR, hdΨ, hdT⟩ := exists_pointedCocycle hg hg' hψ
  have hu := huR 1
  rw [pow_one, Nat.cast_one, one_mul] at hu
  have hd := hdR 3
  rw [Nat.cast_ofNat] at hd
  obtain ⟨hh, hhd⟩ := exists_coverPotential hg hG hu1 hd1 huV hdV hu hd huΨ hdΨ huT hdT
  exact ⟨zu, zd, Vu, Vd, hh, hzu, hzd, hu1 1, hd1 1, huV, hdV, hu, hd, hhd⟩

/-- **The Euler classes on the bundle of covers**: cocycles of the class upstairs and of the one
pulled back from downstairs, their difference a coboundary on the surface with boundary, with the
values `2 g' - 2`, `3 (2 g - 2)` and `2` on the transfer. -/
theorem exists_coverEuler (hm : 1 ≤ m) (hg : Closing.TwistKernel (m + 1))
    (hg' : Closing.TwistKernel (m + 1 + 1)) (hG : Closing.TwistKernel (coverGenus m))
    (hG' : Closing.TwistKernel (coverGenus m + 1))
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup (m + 1)) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct (m + 1)).rangeRestrict (wordTwist (m + 1)) ψ)
    {ψ' : groupCohomology (Rep.trivial ℚ (pointedGroup (coverGenus m)) ℚ) 2}
    (hψ' : IsExtensionClass (pointedAct (coverGenus m)).rangeRestrict (wordTwist (coverGenus m)) ψ')
    {B : BoundaryChains ℚ (coverSurfaceProj m) (coverProj m) (coverLoop m)}
    (hB : ∀ x, (B.loop 0).hom (gen ℚ x) = single ![coverTwist m] (.single 1 1)) :
    ∃ (zG zg : cocycles (Rep.trivial ℚ (CoverBundle hg) ℚ) 2)
      (h : (Fin 1 → CoverSurface m) → ℚ),
      π _ 2 zG = bundleEuler hG ψ' (coverAction hg) ∧
      π _ 2 zg = groupCohomology.map (A := Rep.trivial ℚ (pointedGroup (m + 1)) ℚ)
        (B := Rep.trivial ℚ (CoverBundle hg) ℚ)
        (coverDown hg) (𝟙 _) 2 ψ ∧
      inhomogeneousCochains.d (Rep.trivial ℚ (CoverSurface m) ℚ) 1 h =
        (fun y => iCocycles (Rep.trivial ℚ (CoverBundle hg) ℚ) 2 (zG - zg)
          (coverClosed hg ∘ y)) ∧
      ∀ x : Fin 0 → coverBase m,
        pullCochain (B.transfer (coverClosed hg) SemidirectProduct.inr 0)
          (iCocycles (Rep.trivial ℚ (CoverBundle hg) ℚ) 2 zG) x =
            2 * (coverGenus m : ℚ) - 2 ∧
        pullCochain (B.transfer (coverClosed hg) SemidirectProduct.inr 0)
          (iCocycles (Rep.trivial ℚ (CoverBundle hg) ℚ) 2 zg) x =
            3 * (2 * ((m + 1 : ℕ) : ℚ) - 2) ∧
        pullCochain (B.transfer (coverClosed hg) SemidirectProduct.inr 0)
          (iCocycles (Rep.trivial ℚ (CoverBundle hg) ℚ) 2 (zG - zg)) x = 2 := by
  refine (exists_coverData hg hg' hG hG' hψ hψ').elim fun zu h => h.elim fun zd h =>
    h.elim fun Vu h => h.elim fun Vd h => h.elim fun hh h => ?_
  rw [← h.1, ← h.2.1]
  replace h := h.2.2
  have hu1 := h.1
  have hd1 := h.2.1
  replace h := h.2.2
  have huV := h.1
  have hdV := h.2.1
  replace h := h.2.2
  have hu := h.1
  have hd := h.2.1
  have hhd := h.2.2
  refine B.exists_pullbackValues (surjective_coverSurfaceProj m)
    (isZero_groupHomology_ker_coverSurfaceProj hg hm le_rfl)
    (isZero_groupHomology_ker_id (coverBase m) le_rfl)
    (ι := (QuotientGroup.mk' _).comp SemidirectProduct.inl) (fun _ => map_one (coverProj m))
    (surfaceRelator_mem_commutator _) (coverProj_coverTwist m) coverLoop_coverTwist hB
    (QuotientGroup.mk'_surjective _) (pointMap_coverClosed hg hG) (coverDown_coverClosed hg)
    hu1 hd1 hh hhd (σ := SemidirectProduct.inl) (fun _ => rfl) Vu
    (fun a => Vd (coverHom m a)) (fun a b => ?_) (fun a b => ?_) hu
    ((congrArg Vd coverHom_surfaceRelator).trans hd) ?_
  · simp only [← huV, show ∀ c, toFreeBundle (coverRestrict m) (SemidirectProduct.inl c) =
        SemidirectProduct.inl c from fun c => SemidirectProduct.ext rfl (map_one _)]
  · simp only [coverInclude, SemidirectProduct.map_inl, hdV, map_mul]
  · push_cast [coverGenus]
    ring

end StableMappingClass.Kappa

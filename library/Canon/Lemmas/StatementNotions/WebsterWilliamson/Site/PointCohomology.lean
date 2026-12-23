import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.MapsZero
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Transfer
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UnitSection
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The cohomology of a point

The `ℓ`-adic cohomology of a point over an algebraically closed field is that of a projective system
of modules with surjective transition maps. So it vanishes in positive degrees.

## Main results

* `WebsterWilliamson.QuotientStack.IsPoint.ext_eq_zero`: the cohomology in positive degrees.
* `WebsterWilliamson.QuotientStack.IsPoint.bijective_smul_unitSection`: the global sections of a
  constant sheaf.
* `WebsterWilliamson.QuotientStack.IsPoint.valueEnd_comp`: the Frobenius automorphism.
-/

universe w

open CategoryTheory Abelian DerivedCategory Limits StatementNotions.WebsterWilliamson.Edge
open scoped TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- Sections of an injective sheaf extend along monomorphisms. -/
theorem surjective_map_of_injective {R : Type} [CommRing R]
    {E : Sheaf (etaleTopology S F) (ModuleCat.{0} R)} [Injective E] {p q : Chart S F} (f : p ⟶ q)
    [Mono f] : Function.Surjective (E.obj.map f.op) := fun x ↦ by
  have : Injective E.obj := Injective.injective_of_adjoint (sheafificationAdjunction _ _) E
  let i : yoneda.obj p ⋙ ModuleCat.free R ⟶ yoneda.obj q ⋙ ModuleCat.free R :=
    Functor.whiskerRight (yoneda.map f) _
  have (r : (Chart S F)ᵒᵖ) : Mono (i.app r) := (ModuleCat.mono_iff_injective _).2
    (Finsupp.mapDomain_injective fun _ _ ↦ (cancel_mono f).1)
  have : Mono i := NatTrans.mono_of_mono_app i
  let a : yoneda.obj p ⋙ ModuleCat.free R ⟶ E.obj :=
    { app r := ModuleCat.freeDesc (↾fun u : r.unop ⟶ p ↦ E.obj.map u.op x)
      naturality r r' u := ModuleCat.free_hom_ext (X := r.unop ⟶ p) fun v ↦ by
        simp [yoneda] }
  let b : yoneda.obj q ⋙ ModuleCat.free R ⟶ E.obj := Injective.factorThru a i
  have h : i ≫ b = a := Injective.comp_factorThru _ _
  have h' : b.app (.op p) (ModuleCat.freeMk f) = x := by
    simpa [i, a] using congr(($h).app (.op p) (ModuleCat.freeMk (𝟙 p)))
  refine ⟨b.app (.op q) (ModuleCat.freeMk (𝟙 q)), .trans ?_ h'⟩
  simpa using (NatTrans.naturality_apply b f.op (ModuleCat.freeMk (𝟙 q))).symm

/-- A section that vanishes in the quotient comes from the kernel. -/
theorem exists_app_eq {R : Type} [CommRing R]
    {X : ShortComplex (Sheaf (etaleTopology S F) (ModuleCat.{0} R))} (hX : X.ShortExact)
    {p : Chart S F} (x : X.X₂.obj.obj (.op p)) (hx : X.g.hom.app (.op p) x = 0) :
    ∃ y, X.f.hom.app (.op p) y = x := by
  let G : Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤ ModuleCat.{0} R :=
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (.op p)
  have : G.Additive := { }
  have h := hX.exact.map_of_mono_of_preservesKernel G hX.mono_f inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).1 h x hx

namespace IsPoint

variable (hS : S.IsPoint)

section

variable [IsAlgClosed F] {R : Type} [CommRing R]
  {X : ShortComplex (Sheaf (etaleTopology S F) (ModuleCat.{0} R))} (hX : X.ShortExact)

include hX

/-- The transition maps of a quotient of an injective sheaf are surjective. -/
theorem surjective_transition [Injective X.X₂] (m : ℕ) :
    Function.Surjective (hS.transition X.X₃ m.le_succ) := fun x ↦ by
  have := hX.epi_g
  have : Mono (hS.toChart (hS.chart F m) 0 m.le_succ) := ⟨fun f g h ↦ hS.hom_ext (by
    simpa using congrArg Chart.Hom.power h)⟩
  obtain ⟨y, rfl⟩ := hS.surjective_app X.g m x
  obtain ⟨z, rfl⟩ := surjective_map_of_injective (hS.toChart (hS.chart F m) 0 m.le_succ) y
  exact ⟨X.g.hom.app _ z, hS.transition_app X.g m.le_succ z⟩

/-- If the transition maps of the kernel are surjective, sequences of sections lift. -/
theorem exists_sections (h : ∀ m : ℕ, Function.Surjective (hS.transition X.X₁ m.le_succ))
    {e : ∀ m, hS.Sections X.X₃ m} (he : ∀ m, hS.transition X.X₃ m.le_succ (e (m + 1)) = e m) :
    ∃ x : ∀ m, hS.Sections X.X₂ m, (∀ m, hS.transition X.X₂ m.le_succ (x (m + 1)) = x m) ∧
      ∀ m, X.g.hom.app (.op (hS.chart F m)) (x m) = e m := by
  have := hX.epi_g
  let A (m : ℕ) := {x : hS.Sections X.X₂ m // X.g.hom.app (.op (hS.chart F m)) x = e m}
  have key (m : ℕ) (x : A m) : ∃ y : A (m + 1), hS.transition X.X₂ m.le_succ y.1 = x.1 := by
    obtain ⟨y, hy⟩ := hS.surjective_app X.g (m + 1) (e (m + 1))
    obtain ⟨z, hz⟩ := exists_app_eq hX (hS.transition X.X₂ m.le_succ y - x.1) (by
      rw [map_sub, ← transition_app, hy, he, x.2, sub_self])
    obtain ⟨z, rfl⟩ := h m z
    have hz' : X.g.hom.app (.op (hS.chart F (m + 1))) (X.f.hom.app _ z) = 0 :=
      congr(($(X.zero)).hom.app (.op (hS.chart F (m + 1))) z)
    refine ⟨⟨y - X.f.hom.app _ z, ?_⟩, ?_⟩
    · rw [map_sub, hy, hz', sub_zero]
    · rw [map_sub, transition_app, hz, sub_sub_cancel]
  choose y hy using key
  let x (m : ℕ) : A m := Nat.rec ⟨_, (hS.surjective_app X.g 0 (e 0)).choose_spec⟩ y m
  exact ⟨fun m ↦ (x m).1, fun m ↦ hy m (x m), fun m ↦ (x m).2⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A sheaf with surjective transition maps has no cohomology in positive degrees. -/
theorem ext_eq_zero [IsAlgClosed F] [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    {E : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    (hE : ∀ m : ℕ, Function.Surjective (hS.transition E m.le_succ)) (n : ℕ)
    (x : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ) E
      (n + 1)) : x = 0 := by
  induction n generalizing E with
  | zero =>
    let X := ShortComplex.mk (Injective.ι E) (cokernel.π _) (cokernel.condition _)
    have hX : X.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective X.X₂ := inferInstanceAs (Injective (Injective.under E))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hX x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨e, he, he'⟩ := hS.exists_sections hX hE (hS.transition_homSection f)
    obtain ⟨g, rfl⟩ := hS.exists_homSection_eq he
    obtain rfl : g ≫ X.g = f := hS.homSection_injective (funext he')
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hX.comp_extClass, Ext.comp_zero]
  | succ n hn =>
    let X := ShortComplex.mk (Injective.ι E) (cokernel.π _) (cokernel.condition _)
    have hX : X.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective X.X₂ := inferInstanceAs (Injective (Injective.under E))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hX x (Ext.eq_zero_of_injective _) rfl
    rw [hn (hS.surjective_transition hX) y, Ext.zero_comp]

variable [NeZero (ℓ : k)] (b : ℤ)

/-- The constant sections. -/
def constantSection (r : ℤ_[ℓ]) (m : ℕ) : hS.Sections (constantSheaf F ℓ ∅ b) m :=
  LocallyConstant.const _ (Ideal.Quotient.mk _ r)

theorem transition_constantSection (r : ℤ_[ℓ]) (m : ℕ) :
    hS.transition (constantSheaf F ℓ ∅ b) m.le_succ (hS.constantSection b r (m + 1)) =
      hS.constantSection b r m := rfl

theorem exists_constantSection_eq {m : ℕ} (x : hS.Sections (constantSheaf F ℓ ∅ b) m) :
    ∃ r, hS.constantSection b r m = x := by
  let x' : LocallyConstant ((hS.chart F m).locus ∅) (ℤ_[ℓ] ⧸ (Ideal.span {(ℓ : ℤ_[ℓ])}) ^ m) := x
  let P : (hS.chart F m).locus ∅ := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F), fun _ h ↦ h.elim⟩
  have : Subsingleton (PrimeSpectrum (hS.chart F m).ring) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum F))
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x' P)
  exact ⟨r, LocallyConstant.ext fun Q ↦ hr.trans (congrArg x' (Subsingleton.elim P Q))⟩

theorem surjective_transition_constantSheaf (m : ℕ) :
    Function.Surjective (hS.transition (constantSheaf F ℓ ∅ b) m.le_succ) := fun x ↦ by
  obtain ⟨r, rfl⟩ := hS.exists_constantSection_eq b x
  exact ⟨_, hS.transition_constantSection b r m⟩

theorem constantSection_eq_iff {r s : ℤ_[ℓ]} {m : ℕ} : hS.constantSection (F := F) b r m =
    hS.constantSection b s m ↔ r ≡ s [SMOD (Ideal.span {(ℓ : ℤ_[ℓ])} ^ m • ⊤ : Ideal ℤ_[ℓ])] := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  exact ⟨fun h ↦ DFunLike.congr_fun
      (F := LocallyConstant ((hS.chart F m).locus ∅) (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ m)) h
      ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F), fun _ h ↦ h.elim⟩,
    congrArg (LocallyConstant.const ((hS.chart F m).locus ∅))⟩

theorem homSection_unitSection (m : ℕ) :
    hS.homSection (unitSection ℓ S F b) m = hS.constantSection b 1 m := by
  have h := unitValue_single (k := k) ℓ b m 0
  rw [zpow_zero, Units.val_one] at h
  exact congrArg (LocallyConstant.const ((hS.chart F m).locus ∅)) h

include hS

/-- The global sections of a constant sheaf on a point are the multiples of the unit section. -/
theorem bijective_smul_unitSection :
    Function.Bijective fun r : ℤ_[ℓ] ↦ r • unitSection ℓ S F b := by
  have h (r : ℤ_[ℓ]) (m : ℕ) :
      hS.homSection (r • unitSection ℓ S F b) m = hS.constantSection b r m :=
    (congrArg (fun x : hS.Sections (constantSheaf F ℓ ∅ b) m ↦ r • x)
      (hS.homSection_unitSection b m)).trans (congrArg (hS.constantSection b · m) (mul_one r))
  let I := Ideal.span {(ℓ : ℤ_[ℓ])}
  have hI : IsLocalRing.maximalIdeal ℤ_[ℓ] = I := PadicInt.maximalIdeal_eq_span_p
  have : IsAdicComplete I ℤ_[ℓ] := hI ▸ inferInstance
  refine ⟨fun r s hrs ↦ sub_eq_zero.1 (IsHausdorff.haus' (I := I) _ fun m ↦ ?_), fun f ↦ ?_⟩
  · rw [sub_smodEq_zero, ← hS.constantSection_eq_iff b (F := F), ← h, ← h]
    exact congr(hS.homSection $hrs m)
  · choose r hr using fun m ↦ hS.exists_constantSection_eq b (hS.homSection f m)
    obtain ⟨s, hs⟩ := IsPrecomplete.prec' (I := I) r fun {m n} hmn ↦ by
      rw [← hS.constantSection_eq_iff b (F := F), hr,
        ← hS.transition_eq (hS.transition_homSection f) hmn, ← hr]
      rfl
    exact ⟨s, hS.homSection_injective (funext fun m ↦ (h s m).trans
      (((hS.constantSection_eq_iff b).2 (hs m)).symm.trans (hr m)))⟩

/-- The Frobenius automorphism acts on the global sections of `Λ(b)` by `q ^ (-b)`. -/
theorem valueEnd_comp (f : regularSheaf S F ℓ ⟶ constantSheaf F ℓ ∅ b) :
    valueEnd F (regularAut ℓ) ∅ ≫ f = (twistUnit k ℓ b).1 • f := by
  obtain ⟨r, rfl⟩ := (hS.bijective_smul_unitSection b).2 f
  let v : regularSheaf S F ℓ ⟶ regularSheaf S F ℓ := valueEnd F (regularAut ℓ) ∅
  have hv : v ≫ unitSection ℓ S F b = _ := valueEnd_comp_unitSection ℓ F b
  change v ≫ (r • unitSection ℓ S F b) = (twistUnit k ℓ b).1 • r • unitSection ℓ S F b
  rw [Linear.comp_smul, hv, smul_comm]

variable (F ℓ) (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

/-- The cohomology of a point vanishes outside degree zero. -/
theorem subsingleton_maps [IsAlgClosed F] {a : ℤ} (ha : a ≠ 0) :
    Subsingleton (Maps ℤ_[ℓ] K (regularSheaf S F ℓ)
      ((singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) a) := by
  suffices Subsingleton (ShiftedHom ((singleFunctor _ 0).obj (regularSheaf S F ℓ))
    ((singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) a) from inferInstance
  obtain ha | ha := ha.lt_or_gt
  · exact subsingleton_shiftedHom _ _ ha
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = (n + 1 : ℕ) := ⟨(a - 1).toNat, by omega⟩
    have := hasExt_of_hasDerivedCategory (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    have := subsingleton_of_forall_eq
      (0 : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
        (constantSheaf F ℓ ∅ b) (n + 1))
      (hS.ext_eq_zero (hS.surjective_transition_constantSheaf b) n)
    exact Ext.homEquiv.symm.subsingleton

/-- The cohomology of a point in degree zero. -/
theorem nonempty_maps_equiv : Nonempty (Maps ℤ_[ℓ] K (regularSheaf S F ℓ)
    ((singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) 0 ≃ₗ[K] K) := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ_[ℓ] _ (unitSection ℓ S F b))
    (hS.bijective_smul_unitSection b)
  exact ⟨(Maps.zeroEquiv ℤ_[ℓ] K _ _).symm.trans ((e.symm.baseChange ℤ_[ℓ] K _ _).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ_[ℓ] K K))⟩

variable {F ℓ K b}

/-- The Frobenius automorphism acts on the cohomology of a point by `q ^ (-b)`. -/
theorem map_valueEnd (x : Maps ℤ_[ℓ] K (regularSheaf S F ℓ)
    ((singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b)) 0) :
    Maps.map (X := regularSheaf S F ℓ) (X' := regularSheaf S F ℓ) (valueEnd F (regularAut ℓ) ∅)
      (𝟙 _) 0 x = (Nat.card k : K) ^ (-b) • x := by
  have hu : algebraMap ℤ_[ℓ] K ↑((isUnit_natCard k ℓ).unit ^ (-b)) = (Nat.card k : K) ^ (-b) := by
    have := congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[ℓ] K).toMonoidHom)
      (isUnit_natCard k ℓ).unit (-b))
    rw [Units.val_zpow_eq_zpow_val] at this
    exact this.trans (by simp)
  let v : regularSheaf S F ℓ ⟶ regularSheaf S F ℓ := valueEnd F (regularAut ℓ) ∅
  suffices Maps.map v ((singleFunctor _ 0).map (𝟙 _)) 0 x = (Nat.card k : K) ^ (-b) • x by
    rwa [CategoryTheory.Functor.map_id] at this
  obtain ⟨y, rfl⟩ := (Maps.zeroEquiv ℤ_[ℓ] K _ _).surjective x
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul c f =>
    have hf : v ≫ f = _ := hS.valueEnd_comp b f
    rw [Maps.map_zeroEquiv_tmul, Category.comp_id, hf, ← hu, ← map_smul, algebraMap_smul,
      TensorProduct.tmul_smul]

end IsPoint

end WebsterWilliamson.QuotientStack

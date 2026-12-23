import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.LAdic

section LocallyConstantSheaf

variable {X : Scheme.{u}} (A : Type) [AddCommGroup A]

/-- The presheaf `U ↦ LocallyConstant U A` on `X_ét`. -/
def lcPresheaf : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (LocallyConstant U.unop.left A)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.left.base.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A section of `lcPresheaf A` over `V`, as a locally constant function. -/
abbrev toLC {V : X.Etale} (t : (lcPresheaf A ⋙ forget AddCommGrpCat).obj (op V)) :
    LocallyConstant V.left A :=
  t

variable {A}

/-- `f.left ≫ U.hom = V.hom` for an arrow `f : V ⟶ U` of `X_ét`. -/
theorem etale_w {U V : X.Etale} (f : V ⟶ U) : f.left ≫ U.hom = V.hom :=
  Over.w ((Etale.forget X).map f)

/-- A covering sieve of `X_ét` has, through every point of `U`, a member whose image contains
it (through the geometric point `Spec κ(u)^alg → U`). -/
theorem exists_of_mem_smallEtaleTopology {U : X.Etale} {R : Sieve U}
    (hR : R ∈ X.smallEtaleTopology U) (u : U.left) :
    ∃ (V : X.Etale) (g : V ⟶ U) (v : V.left), R g ∧ g.left v = u := by
  let Ω := AlgebraicClosure (U.left.residueField u)
  let s₀ : Spec (.of Ω) ⟶ U.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField u) Ω)) ≫
      U.left.fromSpecResidueField u
  have hs (a : Spec (.of Ω)) : s₀ a = u := by
    simp only [s₀, Scheme.Hom.comp_apply]
    exact fromSpecResidueField_apply _ _
  let φ : (pointSmallEtale (s₀ ≫ U.hom)).fiber.obj U := Over.homMk s₀ rfl
  obtain ⟨V, g, hg, t, ht⟩ := (pointSmallEtale (s₀ ≫ U.hom)).jointly_surjective R hR φ
  let t' : Over.mk (s₀ ≫ U.hom) ⟶ (Etale.forget X).obj V := t
  refine ⟨V, g, t'.left (default : Spec (.of Ω)), hg, ?_⟩
  have := congrArg (fun m : Over.mk (s₀ ≫ U.hom) ⟶ (Etale.forget X).obj U =>
    m.left (default : Spec (.of Ω))) ht
  have h2 : (t' ≫ (Etale.forget X).map g).left (default : Spec (.of Ω)) =
      s₀ (default : Spec (.of Ω)) := this
  rw [Over.comp_left, Scheme.Hom.comp_apply] at h2
  exact h2.trans (hs _)

/-- Two arrows of `X_ét` into `U` with points over the same point: a compatible family takes
the same value at both. -/
theorem compatible_apply_eq {U : X.Etale} {R : Presieve U}
    {x : Presieve.FamilyOfElements (lcPresheaf A ⋙ forget AddCommGrpCat) R} (hx : x.Compatible)
    {Y₁ Y₂ : X.Etale} {f₁ : Y₁ ⟶ U} {f₂ : Y₂ ⟶ U} (h₁ : R f₁) (h₂ : R f₂) (y₁ : Y₁.left)
    (y₂ : Y₂.left) (h : f₁.left y₁ = f₂.left y₂) :
    toLC A (x f₁ h₁) y₁ = toLC A (x f₂ h₂) y₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ h
  let W : X.Etale := Etale.mk (pullback.fst f₁.left f₂.left ≫ Y₁.hom)
  let g₁ : W ⟶ Y₁ := (Etale.forget X).preimage (Over.homMk (pullback.fst f₁.left f₂.left) rfl)
  let g₂ : W ⟶ Y₂ := (Etale.forget X).preimage (Over.homMk (pullback.snd f₁.left f₂.left) (by
    change pullback.snd f₁.left f₂.left ≫ Y₂.hom = pullback.fst f₁.left f₂.left ≫ Y₁.hom
    rw [← etale_w f₁, ← etale_w f₂, pullback.condition_assoc]))
  have hg : g₁ ≫ f₁ = g₂ ≫ f₂ := (Etale.forget X).map_injective (Over.OverMorphism.ext (by
    simp only [Functor.map_comp, Functor.map_preimage, g₁, g₂, Over.comp_left]
    exact pullback.condition))
  have e₁ : g₁.left = pullback.fst f₁.left f₂.left := by
    change ((Etale.forget X).map g₁).left = _
    rw [Functor.map_preimage]
    rfl
  have e₂ : g₂.left = pullback.snd f₁.left f₂.left := by
    change ((Etale.forget X).map g₂).left = _
    rw [Functor.map_preimage]
    rfl
  have := congrArg (fun t : LocallyConstant W.left A => t z) (hx g₁ g₂ h₁ h₂ hg)
  change toLC A (x f₁ h₁) (g₁.left z) = toLC A (x f₂ h₂) (g₂.left z) at this
  rw [e₁, e₂] at this
  exact (congrArg (toLC A (x f₁ h₁)) hz₁).symm.trans (this.trans (congrArg _ hz₂))

theorem lcPresheaf_isSheaf : Presheaf.IsSheaf X.smallEtaleTopology (lcPresheaf A) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  choose Y f y hf hy using exists_of_mem_smallEtaleTopology hR
  have key : ∀ {V : X.Etale} (g : V ⟶ U) (hg : R g) (v : V.left),
      toLC A (x g hg) v = toLC A (x (f (g.left v)) (hf _)) (y (g.left v)) :=
    fun g hg v => compatible_apply_eq hx hg (hf _) v _ (hy _).symm
  let s : U.left → A := fun u => toLC A (x (f u) (hf u)) (y u)
  have hs : IsLocallyConstant s := by
    intro T
    refine isOpen_iff_forall_mem_open.2 fun u hu => ?_
    refine ⟨(f u).left '' (toLC A (x (f u) (hf u)) ⁻¹' T), ?_,
      (f u).left.isOpenMap _ ((toLC A (x (f u) (hf u))).isLocallyConstant T),
      ⟨y u, hu, hy u⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    change s _ ∈ T
    rw [show s ((f u).left v) = _ from (key (f u) (hf u) v).symm]
    exact hv
  refine ⟨(⟨s, hs⟩ : LocallyConstant U.left A), fun V g hg => ?_, fun t ht => ?_⟩
  · refine LocallyConstant.ext fun v => ?_
    exact (key g hg v).symm
  · refine LocallyConstant.ext fun u => ?_
    have := congrArg (fun r : (lcPresheaf A ⋙ forget AddCommGrpCat).obj (op (Y u)) =>
      toLC A r (y u)) (ht (f u) (hf u))
    simp only at this
    change toLC A t u = s u
    rw [← hy u]
    exact this.trans (key (f u) (hf u) (y u))

variable (A)

/-- The sheaf `U ↦ LocallyConstant U A` on `X_ét` (the constant sheaf `A`). -/
def lcSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨lcPresheaf A, lcPresheaf_isSheaf⟩

variable {A} {B : Type} [AddCommGroup B]

/-- The map `A_X → B_X` induced by `φ : A →+ B`. -/
def lcSheafMap (φ : A →+ B) : (lcSheaf A : Sheaf X.smallEtaleTopology _) ⟶ lcSheaf B :=
  ObjectProperty.homMk
    { app := fun _ => AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ)
      naturality := fun _ _ _ => rfl }

end LocallyConstantSheaf

section TateTwist

variable (ℓ : ℕ) [NeZero ℓ]

/-- `εₙ = exp(2πi/ℓⁿ) ∈ ℂ`. -/
def rootC (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((ℓ ^ n : ℕ) : ℂ))

theorem rootC_isPrimitiveRoot (n : ℕ) : IsPrimitiveRoot (rootC ℓ n) (ℓ ^ n) :=
  Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ (NeZero.ne ℓ))

/-- `εₙ₊₁^ℓ = εₙ`. -/
theorem rootC_succ_pow (n : ℕ) : rootC ℓ (n + 1) ^ ℓ = rootC ℓ n := by
  rw [rootC, rootC, ← Complex.exp_nat_mul]
  congr 1
  have : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  push_cast
  field_simp
  ring

/-- The structure map `ℂ → Γ(V, 𝒪)` of `V` étale over `Spec ℂ`. -/
def structMap (V : (Spec (.of ℂ)).Etale) : ℂ →+* Γ(V.left, ⊤) :=
  V.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom

/-- Evaluation `Γ(V, 𝒪) → κ(v)` at a point `v`. -/
def ev {V : (Spec (.of ℂ)).Etale} (v : V.left) : Γ(V.left, ⊤) →+* V.left.residueField v :=
  (V.left.Γevaluation v).hom

/-- `εₙ` at the point `v`, in `κ(v)`. -/
def rootAt {V : (Spec (.of ℂ)).Etale} (n : ℕ) (v : V.left) : V.left.residueField v :=
  ev v (structMap V (rootC ℓ n))

theorem rootAt_isPrimitiveRoot {V : (Spec (.of ℂ)).Etale} (n : ℕ) (v : V.left) :
    IsPrimitiveRoot (rootAt ℓ n v) (ℓ ^ n) :=
  (rootC_isPrimitiveRoot ℓ n).map_of_injective ((ev v).comp (structMap V)).injective

theorem rootAt_succ_pow {V : (Spec (.of ℂ)).Etale} (n : ℕ) (v : V.left) :
    rootAt ℓ (n + 1) v ^ ℓ = rootAt ℓ n v := by
  rw [rootAt, rootAt, ← map_pow, ← map_pow, rootC_succ_pow]

theorem exists_pow_eq {V : (Spec (.of ℂ)).Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (v : V.left) : ∃ i < ℓ ^ n, rootAt ℓ n v ^ i = ev v ζ :=
  (rootAt_isPrimitiveRoot ℓ n v).eq_pow_of_pow_eq_one (by rw [← map_pow, hζ, map_one])

/-- The discrete logarithm `log_{εₙ} ζ(v) ∈ ℤ/ℓⁿ` of an `ℓⁿ`-th root of unity `ζ`. -/
def logFun {V : (Spec (.of ℂ)).Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)} (hζ : ζ ^ ℓ ^ n = 1)
    (v : V.left) : ZMod (ℓ ^ n) :=
  ((exists_pow_eq ℓ n hζ v).choose : ℕ)

theorem logFun_spec {V : (Spec (.of ℂ)).Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (v : V.left) (i : ℕ) :
    (i : ZMod (ℓ ^ n)) = logFun ℓ n hζ v ↔ rootAt ℓ n v ^ i = ev v ζ := by
  have hj := (exists_pow_eq ℓ n hζ v).choose_spec.2
  change _ = (((exists_pow_eq ℓ n hζ v).choose : ℕ) : ZMod (ℓ ^ n)) ↔ _
  generalize (exists_pow_eq ℓ n hζ v).choose = j at hj ⊢
  have h := rootAt_isPrimitiveRoot ℓ n v
  have hfin : IsOfFinOrder (rootAt ℓ n v) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero (NeZero.ne _), h.pow_eq_one⟩
  have := hfin.pow_eq_pow_iff_modEq (n := i) (m := j)
  rw [← h.eq_orderOf, hj] at this
  rw [ZMod.natCast_eq_natCast_iff]
  exact this.symm

theorem isClosed_logFun_fiber {V : (Spec (.of ℂ)).Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (c : ZMod (ℓ ^ n)) : IsClosed (logFun ℓ n hζ ⁻¹' {c}) := by
  have : logFun ℓ n hζ ⁻¹' {c} =
      (V.left.basicOpen (structMap V (rootC ℓ n) ^ c.val - ζ) : Set V.left)ᶜ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, SetLike.mem_coe]
    rw [← evaluation_eq_zero_iff_notMem_basicOpen V.left (U := ⊤) v trivial]
    change _ ↔ ev v _ = 0
    rw [map_sub, map_pow, sub_eq_zero, ← rootAt, ← logFun_spec, ZMod.natCast_zmod_val, eq_comm]
  rw [this]
  exact (V.left.basicOpen _).isOpen.isClosed_compl

/-- `v ↦ log_{εₙ} ζ(v)` is locally constant: the section `ζ^{⊗1}` of `ℤ/ℓⁿ`. -/
def logLC {V : (Spec (.of ℂ)).Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)} (hζ : ζ ^ ℓ ^ n = 1) :
    LocallyConstant V.left (ZMod (ℓ ^ n)) where
  toFun := logFun ℓ n hζ
  isLocallyConstant := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun c => ?_
    have : logFun ℓ n hζ ⁻¹' {c} =
        (⋃ c' ∈ ({c}ᶜ : Set (ZMod (ℓ ^ n))), logFun ℓ n hζ ⁻¹' {c'})ᶜ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      exact ⟨fun h i hi h' => hi (h'.symm.trans h), fun h => by_contra fun hc => h _ hc rfl⟩
    rw [this]
    exact ((Set.toFinite _).isClosed_biUnion fun c' _ =>
      isClosed_logFun_fiber ℓ n hζ c').isOpen_compl

theorem logFun_pow {V : (Spec (.of ℂ)).Etale} (n : ℕ) {ζ : Γ(V.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (a : ℕ) (hζ' : (ζ ^ a) ^ ℓ ^ n = 1) (v : V.left) :
    logFun ℓ n hζ' v = a * logFun ℓ n hζ v := by
  have hj := (logFun_spec ℓ n hζ v _).1 (ZMod.natCast_zmod_val _)
  have := (logFun_spec ℓ n hζ' v (a * (logFun ℓ n hζ v).val)).2 (by
    rw [map_pow, ← hj, ← pow_mul, mul_comm])
  rw [← this, Nat.cast_mul, ZMod.natCast_zmod_val]

theorem structMap_comp {U V : (Spec (.of ℂ)).Etale} (f : V ⟶ U) (c : ℂ) :
    structMap V c = f.left.appTop.hom (structMap U c) := by
  change (V.hom.appTop).hom _ = (f.left.appTop).hom ((U.hom.appTop).hom _)
  rw [← etale_w f, Scheme.Hom.comp_appTop]
  rfl

theorem ev_map {U V : (Spec (.of ℂ)).Etale} (f : V ⟶ U) (v : V.left) (t : Γ(U.left, ⊤)) :
    (f.left.residueFieldMap v).hom (ev (f.left v) t) = ev v (f.left.appTop.hom t) := by
  have := congrArg (fun φ => φ.hom t) (Γevaluation_naturality f.left v)
  simpa [ev] using this

theorem logFun_map {U V : (Spec (.of ℂ)).Etale} (f : V ⟶ U) (n : ℕ) {ζ : Γ(U.left, ⊤)}
    (hζ : ζ ^ ℓ ^ n = 1) (hζ' : (f.left.appTop.hom ζ) ^ ℓ ^ n = 1) (v : V.left) :
    logFun ℓ n hζ (f.left v) = logFun ℓ n hζ' v := by
  have hj := (logFun_spec ℓ n hζ (f.left v) _).1 (ZMod.natCast_zmod_val _)
  have := congrArg (f.left.residueFieldMap v).hom hj
  rw [map_pow, rootAt, ev_map, ev_map, ← structMap_comp] at this
  rw [← (logFun_spec ℓ n hζ' v _).2 this, ZMod.natCast_zmod_val]

/-- The `ℓ`-adic system `(ℤ/ℓⁿ)ₙ` of locally constant functions on `(Spec ℂ)_ét`, with the
reductions `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` as transition maps. -/
def lcEllAdicSystem : (Spec (.of ℂ)).EllAdicSystem ℓ where
  obj n := lcSheaf (ZMod (ℓ ^ n))
  π n := lcSheafMap (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom
  nsmul_id n := by
    apply (sheafToPresheaf _ _).map_injective
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    ext U s
    simp only [NatTrans.app_nsmul, NatTrans.app_zero, AddCommGrpCat.hom_nsmul,
      AddCommGrpCat.hom_zero, AddMonoidHom.nsmul_apply, AddMonoidHom.zero_apply, NatTrans.id_app,
      AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
    change ((ℓ ^ n : ℕ) • (s : LocallyConstant U.unop.left (ZMod (ℓ ^ n)))) = 0
    refine LocallyConstant.ext fun v => ?_
    change (ℓ ^ n : ℕ) • (show LocallyConstant U.unop.left (ZMod (ℓ ^ n)) from s) v = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The Tate twist `((ℤ/ℓⁿ)(1))ₙ = (μ_{ℓⁿ})ₙ` on `(Spec ℂ)_ét`, trivialised by
`εₙ = exp(2πi/ℓⁿ)`: `ζ^{⊗1}` is `v ↦ log_{εₙ} ζ(v)`. -/
def tateTwistComplex : (Spec (.of ℂ)).TateTwist ℓ 1 where
  toEllAdicSystem := lcEllAdicSystem ℓ
  gen n _ _ hζ _ := logLC ℓ n hζ
  gen_pow n U ζ hζ hu a ha hζ' hu' := by
    rw [zpow_one, ZMod.coe_unitOfCoprime]
    refine LocallyConstant.ext fun v => ?_
    change logFun ℓ n hζ' v = (a : ZMod (ℓ ^ n)).val • logFun ℓ n hζ v
    rw [logFun_pow ℓ n hζ a hζ' v, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id]
  map_gen n U V f ζ hζ hu hζ' hu' :=
    LocallyConstant.ext fun v => logFun_map ℓ f n hζ hζ' v
  π_gen n U ζ hζ hu hζ' hu' := by
    refine LocallyConstant.ext fun v => ?_
    change ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)) (logFun ℓ (n + 1) hζ v) =
      logFun ℓ n hζ' v
    have hj := (logFun_spec ℓ (n + 1) hζ v _).1 (ZMod.natCast_zmod_val _)
    have := (logFun_spec ℓ n hζ' v (logFun ℓ (n + 1) hζ v).val).2 (by
      rw [map_pow, ← hj, ← rootAt_succ_pow, ← pow_mul, ← pow_mul, mul_comm])
    rw [← this]
    conv_lhs => rw [← ZMod.natCast_zmod_val (logFun ℓ (n + 1) hζ v)]
    rw [map_natCast]
  dvd_of_nsmul_gen n U _ ζ hζ hu c h := by
    obtain ⟨v⟩ := ‹Nonempty U.left›
    have hv := congrArg (fun t : LocallyConstant U.left (ZMod (ℓ ^ n)) => t v) h
    change c • logFun ℓ n hζ v = 0 at hv
    have hz : IsPrimitiveRoot (ev v ζ) (ℓ ^ n) := by
      refine IsPrimitiveRoot.mk_of_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))
        (by rw [← map_pow, hζ, map_one]) fun k hk hk' hk1 => ?_
      have := ((hu k hk hk').map (ev v)).ne_zero
      rw [map_sub, map_pow, hk1, map_one, sub_self] at this
      exact this rfl
    have hj := (logFun_spec ℓ n hζ v _).1 (ZMod.natCast_zmod_val _)
    refine hz.dvd_of_pow_eq_one _ ?_
    rw [← hj, ← pow_mul, (rootAt_isPrimitiveRoot ℓ n v).pow_eq_one_iff_dvd,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, ← nsmul_eq_mul]
    exact hv
  generates n U s := by
    let t : LocallyConstant U.left (ZMod (ℓ ^ n)) := s
    let R : Sieve U :=
      { arrows := fun V f => ∃ c : ZMod (ℓ ^ n), ∀ v, t (f.left v) = c
        downward_closed := fun {V W f} ⟨c, hc⟩ g => ⟨c, fun w => hc (g.left w)⟩ }
    refine ⟨R, ?_, fun V f ⟨c, hc⟩ => ?_⟩
    · let W : U.left → U.left.Opens := fun u => ⟨t ⁻¹' {t u}, t.isLocallyConstant _⟩
      let Z : U.left → (Spec (.of ℂ)).Etale := fun u => Etale.mk ((W u).ι ≫ U.hom)
      let g : ∀ u, Z u ⟶ U := fun u => (Etale.forget _).preimage (Over.homMk (W u).ι rfl)
      have hg : ∀ u, (g u).left = (W u).ι := fun u => by
        change ((Etale.forget _).map (g u)).left = _
        rw [Functor.map_preimage]
        rfl
      refine GrothendieckTopology.superset_covering _ ?_
        ((ofArrows_mem_smallEtaleTopology_iff g).2 ?_)
      · rw [Sieve.ofArrows, Sieve.generate_le_iff]
        rintro _ _ ⟨u⟩
        refine ⟨t u, fun v => ?_⟩
        have hv : (g u).left v = (W u).ι v := by rw [hg u]; rfl
        rw [hv]
        exact v.2
      · refine Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ⟨u, ?_⟩
        rw [hg u]
        exact ⟨⟨u, rfl⟩, rfl⟩
    · have hε := rootC_isPrimitiveRoot ℓ n
      have hζ0 : structMap V (rootC ℓ n) ^ ℓ ^ n = 1 := by rw [← map_pow, hε.pow_eq_one, map_one]
      refine ⟨structMap V (rootC ℓ n), hζ0,
        fun k hk hk' => ?_, c.val, ?_⟩
      · rw [← map_pow, ← map_one (structMap V), ← map_sub]
        exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hε.pow_ne_one_of_pos_of_lt hk.ne' hk'))).map _
      · refine LocallyConstant.ext fun v => ?_
        change t (f.left v) = c.val • logFun ℓ n hζ0 v
        have h1 := (logFun_spec ℓ n hζ0 v 1).2 (pow_one _)
        rw [hc v, ← h1, Nat.cast_one, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- The Tate twist `((ℤ/2ⁿ)(1))ₙ = (μ_{2ⁿ})ₙ` on `(Spec ℂ)_ét` (Poonen, Definition 7.5.8, at
`X = Spec ℂ`, `ℓ = 2`, `m = 1`): the system of locally constant `ℤ/2ⁿ`-valued functions, with
`ζ^{⊗1} = log_{εₙ} ζ`, `εₙ = exp(2πi/2ⁿ)`. -/
def tateC2 : (Spec (.of ℂ)).TateTwist 2 1 :=
  tateTwistComplex 2

/-- The Tate twist `(ℤ/3)(1) = μ₃` on `(Spec ℂ)_ét` (Poonen, Definition 7.5.8, at `X = Spec ℂ`,
`n = 3`, `m = 1`): the sheaf of locally constant
`ℤ/3`-valued functions, with `ζ^{⊗1} = log_ε ζ`, `ε = exp(2πi/3)`. It is the level `1` of the
system `((ℤ/3ⁿ)(1))ₙ`. -/
def mu3 : (Spec (.of ℂ)).TateTwistSheaf 3 1 :=
  (tateTwistComplex 3).level 1

end TateTwist

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.LAdic

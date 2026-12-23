import Canon.Lemmas.SatakeTheory.CompactDeRham.LevelComparison
import Canon.Lemmas.SatakeTheory.CompactDeRham.LevelTrace
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.CupValues

/-!
# Compactly supported cohomology and the pushforward along a closed immersion

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties of constant codimension. The
compactly supported cohomology of a piece `Z'` of `Y` in the image of a module is that of the
preimage of `Z'` in the module, naturally, compatibly with extension by zero to a closed subset
and, through the Gysin map, with the restriction of de Rham cohomology.

## Main results

* `SatakeTheory.LevelTransfer.exists_compactDeRhamIso`
-/

universe t w v v' u u' u₀

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement TopologicalSpace

noncomputable section

namespace SatakeTheory.LevelTransfer

section Image

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O : C} {O' : D} {d : ℕ} (τ : Ext (F.obj O) O' d)

/-- The images of extensions in an integer degree followed by a class. -/
def imageComp (M : C) {i i' : ℤ} (h : i + d = i') :
    IntExt M O i →ₗ[k] IntExt (F.obj M) O' i' where
  toFun b m := if hm : d ≤ m.1 then
    ((b ⟨m.1 - d, by have := m.2; omega⟩).mapExactFunctor F).comp τ (Nat.sub_add_cancel hm) else 0
  map_add' b b' := funext fun m => by
    by_cases hm : d ≤ m.1 <;> simp [hm]
  map_smul' c b := funext fun m => by
    by_cases hm : d ≤ m.1 <;> simp [hm]

/-- The value in a natural degree. -/
theorem imageComp_apply {M : C} {i i' : ℤ} (h : i + d = i') (b : IntExt M O i) {m : ℕ}
    (hm : (m : ℤ) = i) :
    imageComp (k := k) F τ M h b ⟨m + d, by omega⟩ =
      ((b ⟨m, hm⟩).mapExactFunctor F).comp τ rfl := by
  have key : ∀ (l : ℕ) (hl : (l : ℤ) = i) (h' : l + d = m + d),
      ((b ⟨l, hl⟩).mapExactFunctor F).comp τ h' =
        ((b ⟨m, hm⟩).mapExactFunctor F).comp τ rfl := by
    intro l hl h'
    obtain rfl : l = m := by omega
    rfl
  exact (dif_pos (Nat.le_add_left d m)).trans (key _ _ _)

/-- The images of extensions of another object. -/
theorem imageComp_precomp {M N : C} (f : M ⟶ N) {i i' : ℤ} (h : i + d = i') (b : IntExt N O i) :
    imageComp (k := k) F τ M h (IntExt.precomp (k := k) f O i b) =
      IntExt.precomp (k := k) (F.map f) O' i' (imageComp (k := k) F τ N h b) := by
  refine funext fun m => ?_
  by_cases hm : d ≤ m.1
  · simp only [imageComp, IntExt.precomp, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hm]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)
  · simp [imageComp, IntExt.precomp, hm]

/-- The images of extensions along a commutative square. -/
theorem precomp_imageComp {M N : C} {M' N' : D} {θ : M' ⟶ F.obj M} {η : N' ⟶ F.obj N} {f : M ⟶ N}
    {f' : M' ⟶ N'} (hf : θ ≫ F.map f = f' ≫ η) {i i' : ℤ} (h : i + d = i') (b : IntExt N O i) :
    IntExt.precomp (k := k) θ O' i' (imageComp (k := k) F τ M h (IntExt.precomp (k := k) f O i b)) =
      IntExt.precomp (k := k) f' O' i'
        (IntExt.precomp (k := k) η O' i' (imageComp (k := k) F τ N h b)) := by
  rw [imageComp_precomp, ← IntExt.precomp_comp, hf, IntExt.precomp_comp]

variable {F τ} in
/-- Bijectivity in natural degrees and vanishing below the degree of the class give bijectivity in
all integer degrees. -/
theorem bijective_imageComp {M : C} {i i' : ℤ} (h : i + d = i')
    (hτ : ∀ i : ℕ, Function.Bijective fun y : Ext M O i =>
      (y.mapExactFunctor F).comp τ (rfl : i + d = i + d))
    (h0 : ∀ q < d, Subsingleton (Ext (F.obj M) O' q)) :
    Function.Bijective (imageComp (k := k) F τ M h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => funext fun ⟨m, hm⟩ => (hτ m).1 ?_,
    fun c => ?_⟩
  · refine (imageComp_apply F τ h b hm).symm.trans ((congrFun hb _).trans ?_)
    simp
  · choose s hs using fun m => (hτ m).2
    refine ⟨fun m => s m.1 (c ⟨m.1 + d, by have := m.2; omega⟩), funext fun ⟨m', hm'⟩ => ?_⟩
    obtain hm | hm := lt_or_ge m' d
    · exact (h0 m' hm).elim _ _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact (imageComp_apply F τ h _ (by omega)).trans (hs m _)

/-- Functionals corresponding under a class into the image and one out of it have corresponding
values on composites in integer degrees. -/
theorem apply_comp_imageComp {g : Ext O' (F.obj O) d} {N N' : ℕ} (hN : d + N + d = N')
    {t : Module.Dual k (Ext O O N)} {t' : Module.Dual k (Ext O' O' N')}
    (ht : ∀ c, t' (CupTransfer.pushTop (k := k) F g τ hN c) = t c) {M : C} {p q p' q' : ℤ}
    (h : p + q = N) (h' : p' + q' = N') (hp : p + d = p') (hq : q + d = q') (x : IntExt O M p)
    (x' : IntExt O' (F.obj M) p')
    (hx : ∀ (m : ℕ) (hm : (m : ℤ) = p), x' ⟨d + m, by omega⟩ =
      g.comp ((x ⟨m, hm⟩).mapExactFunctor F) rfl)
    (hx₀ : p < 0 → x' = 0) (b : IntExt M O q) :
    t' (IntExt.comp (k := k) O' (F.obj M) p' q' N' h' x' (imageComp (k := k) F τ M hq b)) =
      t (IntExt.comp (k := k) O M p q N h x b) := by
  obtain hp₀ | hp₀ := lt_or_ge p 0
  · have := subsingleton_intExt (A := O) (B := M) hp₀
    rw [hx₀ hp₀, Subsingleton.elim x 0]
    simp
  obtain hq₀ | hq₀ := lt_or_ge q 0
  · have := subsingleton_intExt (A := M) (B := O) hq₀
    rw [Subsingleton.elim b 0]
    simp
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp₀
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hq₀
  rw [CupTransfer.comp_apply_nat _ _ _ (j := d + m) (i := l + d) (by omega) (by omega),
    CupTransfer.comp_apply_nat _ _ _ rfl rfl, hx m rfl, imageComp_apply F τ hq b rfl, ← ht,
    CupTransfer.pushTop_comp]

end Image

section Family

/-- Bijections from the members of a family after a shift, the members before it being trivial. -/
theorem bijective_shift {E E' : ℕ → Type*} [∀ p, Nonempty (E' p)] {d : ℕ}
    {χ : ∀ n, E' (n + d) → E n} (hχ : ∀ n, Function.Bijective (χ n))
    (h0 : ∀ p < d, Subsingleton (E' p)) :
    Function.Bijective fun (φ : ∀ p, E' p) n => χ n (φ (n + d)) := by
  refine ⟨fun φ φ' h => funext fun p => ?_, fun ψ => ?_⟩
  · obtain hp | hp := lt_or_ge p d
    · exact (h0 p hp).elim _ _
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
      exact (hχ n).1 (congrFun h n)
  · have : ∀ p, ∃ x : E' p, ∀ n (h : n + d = p), χ n (h ▸ x) = ψ n := fun p => by
      obtain hp | hp := lt_or_ge p d
      · exact ⟨Classical.arbitrary _, fun n h => absurd h (by omega)⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
        obtain ⟨x, hx⟩ := (hχ n).2 (ψ n)
        refine ⟨x, fun m h => ?_⟩
        obtain rfl : m = n := by omega
        exact hx
    choose φ hφ using this
    exact ⟨φ, funext fun n => hφ _ n rfl⟩

end Family

section Dual

variable {k : Type t} [Field k] {X Y : TopCat.{u₀}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₀}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u₀}} [Linear k (SheafOfModules.{u₀} R)]
  [Linear k (SheafOfModules.{u₀} S)] [HasExt.{w} (SheafOfModules.{u₀} R)]
  [HasExt.{w} (SheafOfModules.{u₀} S)] (F : SheafOfModules.{u₀} R ⥤ SheafOfModules.{u₀} S)
  [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O : SheafOfModules.{u₀} R} {O' : SheafOfModules.{u₀} S} {n d : ℕ} (τ : Ext (F.obj O) O' d)

section Push

variable {Z : Set X} {hZ : IsLocallyClosed Z} {Z' : Set Y} {hZ' : IsLocallyClosed Z'}
  (θ : F ⋙ extendByZero (R := S) hZ' ⟶ extendByZero (R := R) hZ ⋙ F)

/-- The push of extensions with supports through a class out of an image. -/
def pushSupported (M : SheafOfModules.{u₀} R) (j : ℤ) :
    IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j) →ₗ[k]
      IntExt ((extendByZero hZ').obj (F.obj M)) O' (((n + d : ℕ) : ℤ) - j) :=
  (IntExt.precomp (θ.app M) O' _).comp
    (imageComp F τ ((extendByZero hZ).obj M) (by push_cast; ring))

end Push

variable {Z : Set X} {hZ : IsLocallyClosed Z} {Z' : Set Y} {hZ' : IsLocallyClosed Z'}
  (θ : F ⋙ extendByZero (R := S) hZ' ≅ extendByZero (R := R) hZ ⋙ F)

variable {F τ} in
/-- The push is bijective if the class is so on all modules. -/
theorem bijective_pushSupported
    (hτ : ∀ M, (∀ i, Function.Bijective fun y : Ext M O i =>
      (y.mapExactFunctor F).comp τ (rfl : i + d = i + d)) ∧
        ∀ q < d, Subsingleton (Ext (F.obj M) O' q))
    (M : SheafOfModules.{u₀} R) (j : ℤ) :
    Function.Bijective (pushSupported (k := k) (n := n) F τ θ.hom M j) := by
  have h : Function.Bijective (IntExt.precomp (k := k) (θ.hom.app M) O'
      (((n + d : ℕ) : ℤ) - j)) := by
    refine ⟨fun b b' hb => ?_, fun b => ⟨IntExt.precomp (k := k) (θ.inv.app M) O' _ b, ?_⟩⟩
    · have h' := congrArg (IntExt.precomp (k := k) (θ.inv.app M) O' _) hb
      rwa [← IntExt.precomp_comp, ← IntExt.precomp_comp, Iso.inv_hom_id_app, IntExt.precomp_id,
        IntExt.precomp_id] at h'
    · rw [← IntExt.precomp_comp, Iso.hom_inv_id_app, IntExt.precomp_id]
  exact h.comp (bijective_imageComp _ (hτ _).1 (hτ _).2)

variable {F τ} in
/-- **Dual extensions with supports agree** along an exact functor with a class bijective on all
modules and functionals making the endomorphisms dual to the top extensions. -/
theorem exists_dualIso
    (hτ : ∀ M, (∀ i, Function.Bijective fun y : Ext M O i =>
      (y.mapExactFunctor F).comp τ (rfl : i + d = i + d)) ∧
        ∀ q < d, Subsingleton (Ext (F.obj M) O' q))
    {t : Module.Dual k (Ext O O (2 * n))} {t' : Module.Dual k (Ext O' O' (2 * (n + d)))}
    (ht : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ t))
    (ht' : Function.Bijective
      ((yonedaMap k O' (2 * (n + d)) O' (2 * (n + d)) 0 (add_zero _)).compr₂ t')) (j : ℤ) :
    ∃ χ : F ⋙ SupportDual.equivariantFunctor k O' hZ' (n + d) j ≅
        SupportDual.equivariantFunctor k O hZ n j,
      ∀ M (φ : SupportDual.equivariant (k := k) O' (F.obj M) hZ' (n + d) j)
        (b : IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j)),
          t (((χ.hom.app M).hom φ).1 b) = t' (φ.1 (pushSupported (k := k) F τ θ.hom M j b)) := by
  let e := fun M : SheafOfModules.{u₀} R =>
    LinearEquiv.ofBijective _ (SupportDual.bijective_functional (M := M) t ht hZ j)
  let e' := fun M : SheafOfModules.{u₀} S =>
    LinearEquiv.ofBijective _ (SupportDual.bijective_functional (M := M) t' ht' hZ' j)
  let T := fun M => LinearEquiv.ofBijective _ (bijective_pushSupported (k := k) (n := n) θ hτ M j)
  let χ := fun M => ((e' (F.obj M)).trans (T M).dualMap).trans (e M).symm
  have hχ : ∀ M φ b, t ((χ M φ).1 b) = t' (φ.1 (pushSupported (k := k) F τ θ.hom M j b)) :=
    fun M φ b => LinearMap.congr_fun ((e M).apply_symm_apply ((T M).dualMap (e' (F.obj M) φ))) b
  refine ⟨NatIso.ofComponents (fun M => (χ M).toModuleIso) fun {M N} f => ?_, hχ⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => (e N).injective (LinearMap.ext fun b => ?_))
  refine (hχ N _ b).trans (Eq.trans ?_ (hχ M φ _).symm)
  exact congrArg (fun c => t' (φ.1 c))
    (precomp_imageComp F τ (θ.hom.naturality f).symm _ b).symm

end Dual

section Pushforward

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

/-- A module without stalks on the part of dimension `p` has no extensions by `O_p`. -/
theorem subsingleton_ext_structureModuleOfDim {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {p : ℕ}
    (h : ∀ y ∈ dimensionLocus Y p,
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj N)) (q : ℕ) :
    Subsingleton (Ext N (structureModuleOfDim Y p) q) := by
  obtain ⟨U, hd, hc⟩ := Semipurity.exists_opens_compl_dimensionLocus (X := Y) p
  exact subsingleton_of_forall_eq 0 (ext_eq_zero_of_disjoint_stalks hd hc h q _ fun _ hy =>
    isZero_stalkAb_sectionsSupportedIn _ hy)

variable [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [IsProper X.hom] [IsProper Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] {d : ℕ}
  (hd : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d))

include hd in
/-- Identifications on the parts of dimension `n` of `X` and `n + d` of `Y` give one of compactly
supported cohomology. -/
theorem exists_totalIso {Z : Set X.left} {hZ : IsLocallyClosed Z} {Z' : Set Y.left}
    {hZ' : IsLocallyClosed Z'}
    (θ : pushforwardDModule g ⋙ extendByZero (R := differentialOperatorSheaf Y) hZ' ≅
      extendByZero (R := differentialOperatorSheaf X) hZ ⋙ pushforwardDModule g) {j : ℤ}
    (χ : ∀ n, pushforwardDModule g ⋙ SupportDual.equivariantFunctor
        (R := differentialOperatorSheaf Y) k (structureModuleOfDim Y (n + d)) hZ' (n + d) j ≅
      SupportDual.equivariantFunctor (R := differentialOperatorSheaf X) k
        (structureModuleOfDim X n) hZ n j) :
    ∃ Ψ : pushforwardDModule g ⋙ compactDeRham Y hZ' j ≅ compactDeRham X hZ j,
      ∀ M φ n, (Ψ.hom.app M).hom φ n = ((χ n).hom.app M).hom (φ (n + d)) := by
  have h0 : ∀ M p, p < d → Subsingleton (SupportDual.equivariant (k := k)
      (structureModuleOfDim Y p) ((pushforwardDModule g).obj M) hZ' p j) := fun M p hp =>
    subsingleton_equivariant hZ' j fun m _ => subsingleton_ext_structureModuleOfDim
      (fun y hy => (isZero_stalkAb_pushforwardDModule g ((extendByZero hZ).obj M) fun x hx => by
        obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus X).ge (Opens.mem_top x))
        have := dimensionLocus_unique (hd n hn) (hx ▸ hy)
        omega).of_iso ((SheafOfModules.stalkAb _ y).mapIso (θ.app M))) m
  let ψ : pushforwardDModule g ⋙ compactDeRham Y hZ' j ⟶ compactDeRham X hZ j :=
    { app := fun M => ModuleCat.ofHom (LinearMap.pi fun n =>
        ((χ n).hom.app M).hom ∘ₗ LinearMap.proj (n + d))
      naturality := fun M N f => ModuleCat.hom_ext (LinearMap.ext fun φ => funext fun n =>
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((χ n).hom.naturality f)) (φ (n + d))) }
  have : ∀ M, IsIso (ψ.app M) := fun M => (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_shift (fun n => (ConcreteCategory.isIso_iff_bijective ((χ n).hom.app M)).1
      inferInstance) (h0 M))
  have := NatIso.isIso_of_isIso_app ψ
  exact ⟨asIso ψ, fun M φ n => rfl⟩

variable [IsAlgClosed k] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)]
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}
  (hγ : IsFundamentalClass γ)

omit [IsProper X.hom] [IsProper Y.hom] [IsClosedImmersion g.left] [IsAlgClosed k] in
set_option maxHeartbeats 2000000 in
/-- The functionals take the same values on a restricted class and on its restricted Gysin image. -/
theorem apply_ofExt_gysinMap {W : Set X.left} {W' : Set Y.left} (hW : IsClosed W)
    (hW' : IsClosed W')
    (θ : pushforwardDModule g ⋙
        extendByZero (R := differentialOperatorSheaf Y) hW'.isLocallyClosed ⟶
      extendByZero (R := differentialOperatorSheaf X) hW.isLocallyClosed ⋙ pushforwardDModule g)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hr : (pushforwardDModule g).map (restrictToClosed M hW) =
      restrictToClosed ((pushforwardDModule g).obj M) hW' ≫ θ.app M) {n : ℕ}
    {t : Module.Dual k (Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n))}
    {t' : Module.Dual k (Ext (structureModuleOfDim Y (n + d)) (structureModuleOfDim Y (n + d))
      (2 * (n + d)))}
    {τ : Ext ((pushforwardDModule g).obj (structureModuleOfDim X n))
      (structureModuleOfDim Y (n + d)) d}
    (hτ : ∀ c, t' (CupTransfer.pushTop (k := k) (pushforwardDModule g)
      (gysinClassPart γ (n + d) n) τ (show d + 2 * n + d = 2 * (n + d) by omega) c) = t c) {j : ℤ}
    (x : (pointPushforward X j).obj M)
    (b : IntExt ((extendByZero hW.isLocallyClosed).obj M) (structureModuleOfDim X n)
      ((n : ℤ) - j)) :
    t' (SupportDual.ofExt (k := k) (structureModuleOfDim Y (n + d)) ((pushforwardDModule g).obj M)
        hW' (n + d) j (((gysinMap γ j).app M).hom x (n + d))
        (pushSupported (k := k) (pushforwardDModule g) τ θ M j b)) =
      t (SupportDual.ofExt (k := k) (structureModuleOfDim X n) M hW n j (x n) b) := by
  have h : IntExt.precomp (k := k) (restrictToClosed ((pushforwardDModule g).obj M) hW')
      (structureModuleOfDim Y (n + d)) (((n + d : ℕ) : ℤ) - j)
        (pushSupported (k := k) (pushforwardDModule g) τ θ M j b) =
      imageComp (k := k) (pushforwardDModule g) τ M (by push_cast; ring)
        (IntExt.precomp (k := k) (restrictToClosed M hW) (structureModuleOfDim X n) _ b) := by
    rw [imageComp_precomp, hr, IntExt.precomp_comp]
    rfl
  refine (congrArg (fun c => t' (IntExt.comp (k := k) _ _ (((n + d : ℕ) : ℤ) + j)
    (((n + d : ℕ) : ℤ) - j) (2 * (n + d)) (by push_cast; ring)
      (((gysinMap γ j).app M).hom x (n + d)) c)) h).trans ?_
  exact apply_comp_imageComp (pushforwardDModule g) τ
    (show d + 2 * n + d = 2 * (n + d) by omega) hτ (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring) (x n) (((gysinMap γ j).app M).hom x (n + d))
    (fun m hm => LanglandsSatake.gysinMap_apply_part g γ x n ⟨d + m, _⟩ ⟨m, hm⟩ rfl)
    (fun hn => CupTransfer.gysinMap_apply_eq_zero g x (funext fun m => absurd m.2 (by omega)))
    (IntExt.precomp (k := k) (restrictToClosed M hW) _ _ b)

include hd hγ in
set_option maxHeartbeats 2000000 in
/-- **Compactly supported cohomology of an image.** It is that of the module on the preimage,
naturally, for a piece of a closed subset and for the closed subset, compatibly with extension by
zero and, through the Gysin map, with restriction of de Rham cohomology. -/
theorem exists_compactDeRhamIso {Z W : Set X.left} {Z' W' : Set Y.left} (hZ : IsLocallyClosed Z)
    (hZ' : IsLocallyClosed Z') (hW : IsClosed W) (hW' : IsClosed W') (hopen : IsClosed (W \ Z))
    (hopen' : IsClosed (W' \ Z')) (hsub : Z' ⊆ W') (hZZ' : ∀ x, x ∈ Z ↔ g.left x ∈ Z')
    (hWW' : ∀ x, x ∈ W ↔ g.left x ∈ W') (j : ℤ) :
    ∃ (Ψ : pushforwardDModule g ⋙ compactDeRham Y hZ' j ≅ compactDeRham X hZ j)
      (Ψ' : pushforwardDModule g ⋙ compactDeRham Y hW'.isLocallyClosed j ≅
        compactDeRham X hW.isLocallyClosed j),
      (pushforwardDModule g).whiskerLeft (compactDeRhamMap Y hZ' hW' hopen' j) ≫ Ψ'.hom =
        Ψ.hom ≫ compactDeRhamMap X hZ hW hopen j ∧
      gysinMap γ j ≫ (pushforwardDModule g).whiskerLeft (deRhamRestriction Y hW' j) ≫ Ψ'.hom =
        deRhamRestriction X hW j := by
  obtain ⟨θ, θ', hr, hθ⟩ :=
    exists_pieceComparison g hZ hZ' hW hW' hopen hopen' hsub hZZ' hWW'
  choose t t' τ ht ht' hτ hM using exists_levelTrace hγ
  choose χ hχ using fun n => exists_dualIso θ (hM n) (ht n) (ht' n) j
  choose χ' hχ' using fun n => exists_dualIso θ' (hM n) (ht n) (ht' n) j
  obtain ⟨Ψ, hΨ⟩ := exists_totalIso g hd θ χ
  obtain ⟨Ψ', hΨ'⟩ := exists_totalIso g hd θ' χ'
  have hext := fun n (M : SheafOfModules.{u} (differentialOperatorSheaf X)) =>
    (SupportDual.bijective_functional (M := M) (t n) (ht n) hW.isLocallyClosed j).1
  refine ⟨Ψ, Ψ', NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun φ =>
    funext fun n => hext n M (LinearMap.ext fun b => ?_))), NatTrans.ext (funext fun M =>
      ModuleCat.hom_ext (LinearMap.ext fun x => funext fun n => hext n M (LinearMap.ext fun b =>
        ?_)))⟩
  · have h₁ : ((Ψ'.hom.app M).hom (((compactDeRhamMap Y hZ' hW' hopen' j).app
        ((pushforwardDModule g).obj M)).hom φ)) n = ((χ' n).hom.app M).hom
          (((compactDeRhamMap Y hZ' hW' hopen' j).app ((pushforwardDModule g).obj M)).hom φ
            (n + d)) := hΨ' M _ n
    have h₂ := hΨ M φ n
    refine (congrArg (fun ψ => t n (ψ.1 b)) h₁).trans ((hχ' n M _ b).trans (Eq.trans ?_
      (congrArg (fun ψ => t n (ψ.1 (IntExt.precomp (k := k) ((extendByZeroOpen hZ hW hopen).app M)
        _ _ b))) h₂).symm))
    refine Eq.trans ?_ (hχ n M _ _).symm
    exact congrArg (fun c => t' n ((φ (n + d)).1 c))
      (precomp_imageComp (pushforwardDModule g) (τ n) (hθ M) _ b).symm
  · have h₁ : ((Ψ'.hom.app M).hom (((deRhamRestriction Y hW' j).app
        ((pushforwardDModule g).obj M)).hom (((gysinMap γ j).app M).hom x))) n =
          ((χ' n).hom.app M).hom (((deRhamRestriction Y hW' j).app
            ((pushforwardDModule g).obj M)).hom (((gysinMap γ j).app M).hom x) (n + d)) :=
      hΨ' M _ n
    exact (congrArg (fun ψ => t n (ψ.1 b)) h₁).trans ((hχ' n M _ b).trans
      (apply_ofExt_gysinMap g hW hW' θ'.hom (hr M) (hτ n) x b))

end Pushforward

end SatakeTheory.LevelTransfer

end

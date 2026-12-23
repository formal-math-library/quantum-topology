import Canon.Lemmas.Supergeometry.DomainHom
import Canon.Lemmas.Supergeometry.OpenSub
import Canon.Lemmas.Supergeometry.SuperDomain
import Canon.Lemmas.Supergeometry.Values

/-!
# Morphisms into superdomains

A morphism from a supermanifold to a superdomain is given by the pullbacks of the coordinates, which
are any even functions with values in the domain and any odd functions.

## Main definitions

* `Supermanifold.evenCoordinate i`, `Supermanifold.oddCoordinate j`: the coordinates of a
  superdomain.

## Main results

* `Supermanifold.existsUnique_hom`: the coordinate theorem.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

section Glue

variable {M : Supermanifold.{u}}

theorem exists_algHom_glue {R : Type*} [Ring R] [Algebra ℝ R] {ι : Type u} (U : ι → Opens M.space)
    (α : ∀ i, R →ₐ[ℝ] M.functions (U i))
    (h : ∀ i j r, M.restrict (inf_le_left : U i ⊓ U j ≤ U i) (α i r) =
      M.restrict (inf_le_right : U i ⊓ U j ≤ U j) (α j r)) :
    ∃ β : R →ₐ[ℝ] M.functions (iSup U), ∀ i r, M.restrict (le_iSup U i) (β r) = α i r := by
  choose β hβ hu using fun r => M.glue U (fun i => α i r) fun i j => h i j r
  exact ⟨{
    toFun := β
    map_one' := (hu 1 1 fun i => by rw [map_one, map_one]).symm
    map_mul' := fun r s => (hu _ _ fun i => by rw [map_mul, map_mul, hβ, hβ]).symm
    map_zero' := (hu 0 0 fun i => by rw [map_zero, map_zero]).symm
    map_add' := fun r s => (hu _ _ fun i => by rw [map_add, map_add, hβ, hβ]).symm
    commutes' := fun c => (hu _ _ fun i => by rw [AlgHom.commutes, AlgHom.commutes]).symm },
    fun i r => hβ r i⟩

theorem ext_restrict {ι : Type u} {U : ι → Opens M.space} {a b : M.functions (iSup U)}
    (h : ∀ i, M.restrict (le_iSup U i) a = M.restrict (le_iSup U i) b) : a = b := by
  obtain ⟨c, -, hc⟩ := M.glue U (fun i => M.restrict (le_iSup U i) a) fun i j => by
    rw [M.restrict_restrict, M.restrict_restrict]
  exact (hc a fun _ => rfl).trans (hc b fun i => (h i).symm).symm

end Glue

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {T : Supermanifold.{0}}

variable {V V' : Opens (superDomain p q W).space}

/-- The even coordinates, on an open set of a superdomain. -/
def evenCoordinate (i : Fin p) : (superDomain p q W).functions V :=
  ofSmooth (V := openImage V) q (coordinate i)

/-- The odd coordinates, on an open set of a superdomain. -/
def oddCoordinate (j : Fin q) : (superDomain p q W).functions V :=
  ofGrassmann (openImage V) (ExteriorAlgebra.ι ℝ (Pi.single j 1))

theorem restrict_evenCoordinate (h : V ≤ V') (i : Fin p) :
    (superDomain p q W).restrict h (evenCoordinate i) = evenCoordinate i :=
  rfl

theorem restrict_oddCoordinate (h : V ≤ V') (j : Fin q) :
    (superDomain p q W).restrict h (oddCoordinate j) = oddCoordinate j :=
  rfl

theorem parity_evenCoordinate (i : Fin p) :
    ((superDomain p q W).functions V).parity (evenCoordinate i) = evenCoordinate i :=
  Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)

theorem parity_oddCoordinate (j : Fin q) :
    ((superDomain p q W).functions V).parity (oddCoordinate j) = -oddCoordinate j :=
  Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι _)

/-- The value of a function on a superdomain is the augmentation of its value in the exterior
algebra. -/
theorem evalAt_superDomain {V : Opens W} (x : V) (a : grassmannFunctions p q (openImage V)) :
    (superDomain p q W).evalAt (U := V) x a =
      ExteriorAlgebra.algebraMapInv (a.1 ⟨x.1.1, x.1, x.2, rfl⟩) := by
  by_contra h
  let c := (superDomain p q W).evalAt (U := V) x a
  let b : grassmannFunctions p q (openImage V) := a - algebraMap ℝ _ c
  let f := applyForm ExteriorAlgebra.algebraMapInv.toLinearMap b
  let V' : Opens W := ⟨Subtype.val '' {y : V | f.1 ⟨y.1.1, y.1, y.2, rfl⟩ ≠ 0},
    V.2.isOpenMap_subtype_val _ (isOpen_ne_fun (f.2.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) continuous_const)⟩
  have hV' : V' ≤ V := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hx : x.1 ∈ V' := ⟨x, by
    change ExteriorAlgebra.algebraMapInv (a.1 _ - algebraMap ℝ _ c) ≠ 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact sub_ne_zero.2 (Ne.symm h), rfl⟩
  refine evalAt_ne_zero (M := superDomain p q W) (U := V')
    (a := (superDomain p q W).restrict hV' b)
    (isUnit_of_body_ne_zero (W := openImage V') _ ?_) ⟨x.1, hx⟩ ?_
  · rintro ⟨_, _, ⟨y, hy, rfl⟩, rfl⟩
    exact hy
  · refine (evalAt_restrict (M := superDomain p q W) hV' ⟨x.1, hx⟩ b).trans ?_
    refine (map_sub ((superDomain p q W).evalAt (U := V) x) a (algebraMap ℝ _ c)).trans ?_
    exact (congrArg (c - ·) (AlgHom.commutes ((superDomain p q W).evalAt (U := V) x) c)).trans
      (sub_self c)

theorem evalAt_evenCoordinate (x : V) (i : Fin p) :
    (superDomain p q W).evalAt x (evenCoordinate i) = x.1.1 i :=
  (evalAt_superDomain x _).trans (AlgHom.commutes ExteriorAlgebra.algebraMapInv _)

/-- Homomorphisms from the functions on a superdomain which agree on the coordinates are equal. -/
theorem algHom_ext_superDomain {U : Opens T.space} {V : Opens W} {b : T.space → W}
    (hb : ∀ x ∈ U, b x ∈ V) {α α' : (superDomain p q W).functions V →ₐ[ℝ] T.functions U}
    (hv : ∀ i, ∀ x : U, T.evalAt x (α (evenCoordinate i)) = (b x).1 i)
    (he : ∀ i, α (evenCoordinate i) = α' (evenCoordinate i))
    (ho : ∀ j, α (oddCoordinate j) = α' (oddCoordinate j)) : α = α' := by
  refine AlgHom.ext fun a => T.ext_chartEval fun x₀ x hx hxU => ?_
  refine DFunLike.congr_fun (f := (T.chartEval x₀ hx hxU).comp α)
    (g := (T.chartEval x₀ hx hxU).comp α') (algHom_ext_coords (V := openImage V)
      ⟨(b x).1, b x, hb x hxU, rfl⟩ (fun i => ?_) (fun i => ?_) fun j => ?_) a
  · exact (T.algebraMapInv_chartEval _ x₀ hx hxU).trans (hv i ⟨x, hxU⟩)
  · exact congrArg (T.chartEval x₀ hx hxU) (he i)
  · exact congrArg (T.chartEval x₀ hx hxU) (ho j)

/-- Functions on a superdomain can be applied to even functions with values in the domain and odd
functions. -/
theorem exists_algHom_superDomain {X : Fin p → T.functions ⊤} {Θ : Fin q → T.functions ⊤}
    (hX : ∀ i, (T.functions ⊤).parity (X i) = X i) (hΘ : ∀ j, (T.functions ⊤).parity (Θ j) = -Θ j)
    {b : T.space → W} (hb : ∀ i, ∀ x : (⊤ : Opens T.space), T.evalAt x (X i) = (b x).1 i)
    {V : Opens W} {U : Opens T.space} (hU : ∀ x ∈ U, b x ∈ V) :
    ∃ α : (superDomain p q W).functions V →ₐ[ℝ] T.functions U,
      (∀ i, α (evenCoordinate i) = T.restrict le_top (X i)) ∧
        ∀ j, α (oddCoordinate j) = T.restrict le_top (Θ j) := by
  let U' : U → Opens T.space := fun x => chartPreimage (T.chartMap x.1) (T.chartCoords x.1 U)
  have hU' : ∀ x, U' x ≤ U := fun x => T.chartPreimage_chartCoords_le x.1 U
  have hUU : U ≤ iSup U' := fun x hx => Opens.mem_iSup.2
    ⟨⟨x, hx⟩, T.mem_chartPreimage_chartCoords x (T.mem_chartDomain x) hx⟩
  have key : ∀ x : U, ∃ α : (superDomain p q W).functions V →ₐ[ℝ] T.functions (U' x),
      (∀ i, α (evenCoordinate i) = T.restrict le_top (X i)) ∧
        ∀ j, α (oddCoordinate j) = T.restrict le_top (Θ j) := by
    intro x
    let τ := T.chartTriv x.1 _ (T.chartCoords_le x.1 U)
    have hz : ∀ y : T.chartCoords x.1 U, ∃ (z : T.space) (hz : z ∈ T.chartDomain x.1) (hzU : z ∈ U),
        y = T.chartPoint x.1 hz hzU := by
      rintro ⟨_, w, hw, rfl⟩
      exact ⟨_, ((T.chartMap x.1).symm w).2, hw, Subtype.ext (congrArg Subtype.val
        ((T.chartMap x.1).apply_symm_apply w)).symm⟩
    choose z hz hzU hy using hz
    have hy' : ∀ (a : T.functions ⊤) y, (τ (T.restrict le_top a)).1 y =
        T.chartEval x.1 (hz y) (Opens.mem_top (z y)) a := fun a y => by
      refine Eq.trans ?_ (T.chartEval_restrict x.1 le_top (hz y) (hzU y) a)
      refine (congrArg (τ (T.restrict le_top a)).1 (hy y)).trans ?_
      exact congrArg (fun c => (τ c).1 (T.chartPoint x.1 (hz y) (hzU y)))
        (T.restrict_restrict _ _ a).symm
    obtain ⟨Ψ, h₁, h₂⟩ := exists_algHom_coords (q := q) (V := openImage V)
      (X := fun i => τ (T.restrict le_top (X i)))
      (fun i y => by rw [hy', ← T.chartEval_parity, hX])
      (Θ := fun j => τ (T.restrict le_top (Θ j)))
      (fun j y => by rw [hy', ← T.chartEval_parity, hΘ, map_neg])
      (fun y => ⟨(b (z y)).1, b (z y), hU _ (hzU y), rfl⟩) (fun i y => by
        rw [hy']
        exact (T.algebraMapInv_chartEval _ _ _ _).trans (hb i ⟨z y, trivial⟩))
    exact ⟨τ.symm.toAlgHom.comp Ψ, fun i => (congrArg τ.symm (h₁ i)).trans (τ.symm_apply_apply _),
      fun j => (congrArg τ.symm (h₂ j)).trans (τ.symm_apply_apply _)⟩
  choose α hα₁ hα₂ using key
  obtain ⟨β, hβ⟩ := exists_algHom_glue U' α fun x y => DFunLike.congr_fun
    (f := (T.restrict inf_le_left).toAlgHom.comp (α x))
    (g := (T.restrict inf_le_right).toAlgHom.comp (α y))
    (algHom_ext_superDomain (U := U' x ⊓ U' y) (b := b) (fun z hz => hU z (hU' x hz.1))
      (fun i z => by
        change T.evalAt z (T.restrict _ (α x _)) = _
        rw [hα₁, T.restrict_restrict, evalAt_restrict]
        exact hb i _)
      (fun i => by
        change T.restrict _ (α x _) = T.restrict _ (α y _)
        rw [hα₁, hα₁, T.restrict_restrict, T.restrict_restrict])
      fun j => by
        change T.restrict _ (α x _) = T.restrict _ (α y _)
        rw [hα₂, hα₂, T.restrict_restrict, T.restrict_restrict])
  refine ⟨(T.restrict hUU).toAlgHom.comp β, fun i => ?_, fun j => ?_⟩
  · have : β (evenCoordinate i) = T.restrict le_top (X i) :=
      ext_restrict fun x => by rw [hβ, hα₁, T.restrict_restrict]
    exact (congrArg (T.restrict hUU) this).trans (T.restrict_restrict _ _ _)
  · have : β (oddCoordinate j) = T.restrict le_top (Θ j) :=
      ext_restrict fun x => by rw [hβ, hα₂, T.restrict_restrict]
    exact (congrArg (T.restrict hUU) this).trans (T.restrict_restrict _ _ _)

theorem continuous_of_evalAt {X : Fin p → T.functions ⊤} {b : T.space → W}
    (hb : ∀ i, ∀ x : (⊤ : Opens T.space), T.evalAt x (X i) = (b x).1 i) : Continuous b :=
  continuous_induced_rng.2 ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
    (f := fun y => fun i => (b y).1 i) (continuous_pi fun i =>
      ((continuous_evalAt (X i)).comp (continuous_id.subtype_mk fun _ => trivial)).congr
        fun y => hb i ⟨y, trivial⟩))

/-- A morphism with given pullbacks of some functions exists and is unique as soon as this holds
for homomorphisms on open sets. -/
theorem existsUnique_hom_of_local {T N : Supermanifold.{u}} {ι : Type*} {e : ι → N.functions ⊤}
    {X : ι → T.functions ⊤} (hp : ∀ i, (N.functions ⊤).parity (e i) = e i ∧
      (T.functions ⊤).parity (X i) = X i ∨ (N.functions ⊤).parity (e i) = -e i ∧
        (T.functions ⊤).parity (X i) = -X i) (b : C(T.space, N.space))
    (hex : ∀ V : Opens N.space, ∃ α : N.functions V →ₐ[ℝ] T.functions (Opens.comap b V),
      ∀ i, α (N.restrict le_top (e i)) = T.restrict le_top (X i))
    (hext : ∀ V V' : Opens N.space, V ≤ V' →
      ∀ α α' : N.functions V' →ₐ[ℝ] T.functions (Opens.comap b V),
        (∀ i, α (N.restrict le_top (e i)) = T.restrict le_top (X i)) →
          (∀ i, α' (N.restrict le_top (e i)) = T.restrict le_top (X i)) → α = α')
    (hb : ∀ f : Hom T N, (∀ i, f.onGlobal (e i) = X i) → f.toContinuousMap = b) :
    ∃! f : Hom T N, ∀ i, f.onGlobal (e i) = X i := by
  choose α hα using hex
  have hpar : ∀ V a, α V ((N.functions V).parity a) = (T.functions _).parity (α V a) :=
    fun V a => by
    have h := hext V V le_rfl (α V) ((T.functions (Opens.comap b V)).parity.toAlgHom.comp
      ((α V).comp (N.functions V).parity.toAlgHom)) (hα V) fun i => by
      change (T.functions _).parity (α V ((N.functions V).parity _)) = _
      rcases hp i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [← (N.restrict _).map_parity, h₁, hα, ← (T.restrict _).map_parity, h₂]
      · rw [← (N.restrict _).map_parity, h₁, map_neg, map_neg, hα, map_neg,
          ← (T.restrict _).map_parity, h₂, map_neg, neg_neg]
    refine (DFunLike.congr_fun h _).trans ?_
    change (T.functions _).parity (α V ((N.functions V).parity ((N.functions V).parity a))) = _
    rw [(N.functions V).parity_parity]
  let f : Hom T N :=
    { toContinuousMap := b
      pullback := fun V => { α V with map_parity := hpar V }
      pullback_restrict := fun {V V'} h a => DFunLike.congr_fun
        (hext V V' h ((α V).comp (N.restrict h).toAlgHom)
          ((T.restrict (OrderHomClass.mono (Opens.comap b) h)).toAlgHom.comp (α V'))
          (fun i => by
            change α V (N.restrict h _) = _
            rw [N.restrict_restrict, hα]) fun i => by
            change T.restrict _ (α V' _) = _
            rw [hα, T.restrict_restrict]) a }
  refine ⟨f, fun i => ?_, fun g hg => ?_⟩
  · have := hα ⊤ i
    rw [N.restrict_refl] at this
    change T.restrict _ (α ⊤ (e i)) = X i
    rw [this, T.restrict_restrict, T.restrict_refl]
  · refine Hom.ext_of_pullback (hb _ hg) fun V a => ?_
    obtain ⟨c, P, hP⟩ := g
    obtain rfl : c = b := hb _ hg
    refine (DFunLike.congr_fun (hext V V le_rfl (P V).toAlgHom (α V) (fun i => ?_) (hα V)) a).trans
      (T.restrict_refl _ _).symm
    rw [hP, ← hg i]
    exact (T.restrict_restrict _ _ _).symm

/-- **The coordinate theorem**: a morphism into a superdomain is given by the pullbacks of the
coordinates, which are any even functions with values in the domain and any odd functions. -/
theorem existsUnique_hom (T : Supermanifold.{0}) (X : Fin p → T.functions ⊤)
    (Θ : Fin q → T.functions ⊤) (hX : ∀ i, (T.functions ⊤).parity (X i) = X i)
    (hΘ : ∀ j, (T.functions ⊤).parity (Θ j) = -Θ j)
    (hW : ∀ x : (⊤ : Opens T.space), ∃ b ∈ W, ∀ i, T.evalAt x (X i) = b i) :
    ∃! f : Hom T (superDomain p q W), (∀ i, f.onGlobal (evenCoordinate i) = X i) ∧
      ∀ j, f.onGlobal (oddCoordinate j) = Θ j := by
  choose b' hbW hb' using hW
  let b₀ : T.space → W := fun x => ⟨b' ⟨x, trivial⟩, hbW _⟩
  have hb : ∀ i, ∀ x : (⊤ : Opens T.space), T.evalAt x (X i) = (b₀ x).1 i := fun i x => hb' x i
  let b : C(T.space, W) := ⟨b₀, continuous_of_evalAt hb⟩
  have := existsUnique_hom_of_local (T := T) (N := superDomain p q W)
    (e := Sum.elim evenCoordinate oddCoordinate) (X := Sum.elim X Θ) (by
      rintro (i | j)
      · exact .inl ⟨parity_evenCoordinate i, hX i⟩
      · exact .inr ⟨parity_oddCoordinate j, hΘ j⟩) b (fun V => by
      obtain ⟨α, h₁, h₂⟩ := exists_algHom_superDomain hX hΘ hb (V := V) (U := Opens.comap b V)
        fun x hx => hx
      exact ⟨α, by rintro (i | j); exacts [h₁ i, h₂ j]⟩) (fun V V' h α α' hα hα' => by
      refine algHom_ext_superDomain (b := b) (fun x hx => h hx) (fun i x => ?_)
        (fun i => (hα (.inl i)).trans (hα' (.inl i)).symm)
        fun j => (hα (.inr j)).trans (hα' (.inr j)).symm
      exact (congrArg (T.evalAt x) (hα (.inl i))).trans ((evalAt_restrict le_top x _).trans
        (hb i _))) fun f hf => by
      refine ContinuousMap.ext fun x => Subtype.ext (WithLp.ofLp_injective 2 (funext fun i => ?_))
      refine (evalAt_evenCoordinate (q := q) (V := ⊤) ⟨f x, trivial⟩ i).symm.trans ?_
      refine Eq.trans ?_ (hb i ⟨x, trivial⟩)
      rw [show X i = _ from (hf (.inl i)).symm]
      exact ((evalAt_restrict _ (⟨x, trivial⟩ : (⊤ : Opens T.space)) _).trans
        (evalAt_pullback (U := ⊤) f _ ⟨x, trivial⟩)).symm
  simpa only [Sum.forall, Sum.elim_inl, Sum.elim_inr] using this

end Supermanifold

end

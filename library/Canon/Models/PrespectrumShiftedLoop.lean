import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.Models.DiagramSpectrumLoopModels

open CategoryTheory OnePoint MatrixGroupSpectrum

noncomputable section

universe u

namespace PrespectrumLoopShift

/-- The group `natGroup n` has only the identity. -/
theorem natGroup_eq_one {n : ℕ} (A : natGroup n) : A = 1 :=
  Subtype.ext (Submonoid.mem_bot.1 A.2)

/-- The level `(RX)ₘ = ΩXₘ₊₁`: based maps `S¹ → Xₘ₊₁`. -/
abbrev Lev (X : MatrixGroupSpectrum.{u} ℝ natGroup) (m : ℕ) : Type u :=
  SphereLoopSpace 1 (X.base (m + 1))

/-- The first coordinate of `(a, (b, s)₀)` is the first coordinate of `(a, b, s)`. -/
theorem head_cat {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) (s : Fin 1 → ℝ) :
    (Fin.append a (fun _ : Fin 1 => Fin.append b s 0) : Fin (m + 1) → ℝ) 0 =
      Fin.append (Fin.append a b) s 0 := by
  simp only [LoopModels.append_apply, Fin.val_zero]
  by_cases hm : 0 < m
  · simp [hm, show 0 < m + p by omega]
  by_cases hp : 0 < p
  · simp [hm, hp, show 0 < m + p by omega]
  · simp [hm, hp, show ¬ 0 < m + p by omega]

/-- Dropping the first coordinates: `(a, (b, s)₀)` and `(b, s)` splice to `(a, b, s)`. -/
theorem tail_cat {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) (s : Fin 1 → ℝ) :
    Fin.append (Fin.tail (Fin.append a (fun _ : Fin 1 => Fin.append b s 0) :
        Fin (m + 1) → ℝ)) (Fin.tail (Fin.append b s : Fin (p + 1) → ℝ)) =
      Fin.tail (Fin.append (Fin.append a b) s : Fin (m + p + 1) → ℝ) := by
  funext i
  simp only [Fin.tail, LoopModels.append_apply, Fin.val_succ, Fin.val_zero]
  rcases i with ⟨i, hi⟩
  simp only
  by_cases h1 : i + 1 < m
  · simp [h1, show i < m by omega, show i + 1 < m + p by omega]
  by_cases h2 : i < m
  · have e : i + 1 = m := by omega
    by_cases hp : 0 < p
    · simp [h2, hp, e]
    · simp [h2, hp, e]
  · by_cases h3 : i + 1 < m + p
    · simp [h1, h2, h3, show i - m + 1 < p by omega, show i + 1 - m = i - m + 1 by omega]
    · simp only [h2, h3, show ¬ i - m + 1 < p by omega, dite_false]
      exact congrArg s (Fin.ext (by simp; omega))

section RSpec

variable (X : MatrixGroupSpectrum.{u} ℝ natGroup)

/-- The rotated evaluation `ΩXₘ₊₁ × S^{p+1} → Xₗ₊₁`, `(ω, y) ↦ σ(ω(y₀), (y₁, …, y_p))`. -/
def rot (m p l : ℕ) (h : m + p = l) (ω : Lev X m) :
    OnePoint (Fin (p + 1) → ℝ) → X.X (l + 1)
  | OnePoint.some y => X.σ (m + 1) p (l + 1) (by omega)
      (ω.1 (OnePoint.some fun _ => y 0)) (OnePoint.some (Fin.tail y))
  | _ => X.base (l + 1)

/-- Splitting `(t, u) ∈ S¹ × Sᵖ` as the concatenation `(t, u) ∈ S^{p+1}` undoes `rot`. -/
theorem rot_cat (m p l : ℕ) (h : m + p = l) (ω : Lev X m) (t : OnePoint (Fin 1 → ℝ))
    (u : OnePoint (Fin p → ℝ)) :
    rot X m p l h ω (LoopModels.cat 1 p (p + 1) (by omega) t u) =
      X.σ (m + 1) p (l + 1) (by omega) (ω.1 t) u := by
  induction t using OnePoint.rec with
  | infty =>
    change X.base (l + 1) = _
    rw [ω.2, X.σ_base]
  | coe a =>
    induction u using OnePoint.rec with
    | infty => exact (X.σ_infty _ _ _ _ _).symm
    | coe b =>
      change X.σ (m + 1) p (l + 1) _ (ω.1 (OnePoint.some _)) (OnePoint.some _) = _
      congr 3
      · funext i
        rw [Subsingleton.elim i 0, LoopModels.append_cast_apply]
        simp
      · funext i
        simp only [Fin.tail, LoopModels.append_cast_apply, Fin.val_succ]
        rw [dif_neg (by omega)]
        exact congrArg b (Fin.ext (by simp))

/-- The concatenation `S¹ × Sᵖ → S^{p+1}` is onto. -/
theorem cat_surjective (p : ℕ) :
    Function.Surjective fun q : OnePoint (Fin 1 → ℝ) × OnePoint (Fin p → ℝ) =>
      LoopModels.cat 1 p (p + 1) (by omega) q.1 q.2 := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe y =>
    refine ⟨(OnePoint.some fun _ => y 0, OnePoint.some (Fin.tail y)), ?_⟩
    change OnePoint.some _ = OnePoint.some y
    refine congrArg OnePoint.some (funext fun i => ?_)
    rw [LoopModels.append_cast_apply]
    split_ifs with hi
    · exact congrArg y (Fin.ext (by simp; omega))
    · exact congrArg y (Fin.ext (by simp; omega))

/-- `rot` is jointly continuous: it lifts along the proper surjection `id × cat`. -/
theorem continuous_rot (m p l : ℕ) (h : m + p = l) :
    Continuous fun q : Lev X m × OnePoint (Fin (p + 1) → ℝ) => rot X m p l h q.1 q.2 := by
  have hc := LoopModels.continuous_cat 1 p (p + 1) (by omega)
  have hP : IsProperMap (Prod.map (id : Lev X m → Lev X m)
      fun q : OnePoint (Fin 1 → ℝ) × OnePoint (Fin p → ℝ) =>
        LoopModels.cat 1 p (p + 1) (by omega) q.1 q.2) :=
    isProperMap_id.prodMap hc.isProperMap
  have hQ := hP.isClosedMap.isQuotientMap (continuous_id.prodMap hc)
    (Function.surjective_id.prodMap (cat_surjective p))
  rw [hQ.continuous_iff]
  have he : ((fun q : Lev X m × OnePoint (Fin (p + 1) → ℝ) => rot X m p l h q.1 q.2) ∘
      Prod.map id fun q : OnePoint (Fin 1 → ℝ) × OnePoint (Fin p → ℝ) =>
        LoopModels.cat 1 p (p + 1) (by omega) q.1 q.2) =
      fun r => X.σ (m + 1) p (l + 1) (by omega) (r.1.1 r.2.1) r.2.2 :=
    funext fun r => rot_cat X m p l h r.1 r.2.1 r.2.2
  rw [he]
  exact (X.continuous_σ _ _ _ _).comp ((continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

/-- `rot` at the basepoint loop is the basepoint. -/
theorem rot_base (m p l : ℕ) (h : m + p = l) (y : OnePoint (Fin (p + 1) → ℝ)) :
    rot X m p l h ⟨ContinuousMap.const _ (X.base (m + 1)), rfl⟩ y = X.base (l + 1) := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe y => exact X.σ_base _ _ _ _ _

/-- `rot` at the adjoint loop `σ̃x` is `σ(x, -)`. -/
theorem rot_adjoint (m p l : ℕ) (h : m + p = l) (x : X.X m) (y : OnePoint (Fin (p + 1) → ℝ)) :
    rot X m p l h (X.adjointStructureMap m 1 x) y = X.σ m (p + 1) (l + 1) (by omega) x y := by
  induction y using OnePoint.rec with
  | infty => exact (X.σ_infty _ _ _ _ _).symm
  | coe y =>
    change X.σ (m + 1) p (l + 1) _ (X.σ m 1 (m + 1) rfl x (OnePoint.some _))
      (OnePoint.some _) = _
    rw [X.σ_assoc]
    refine (LoopModels.σ_cast X (show p + 1 = 1 + p by omega) (by omega) (by omega) x
      _).symm.trans ?_
    refine congrArg (fun z => X.σ m (p + 1) (l + 1) (by omega) x (OnePoint.some z))
      (funext fun i => ?_)
    simp only [Function.comp_apply, LoopModels.append_apply, Fin.val_cast, Fin.tail]
    split_ifs with hi
    · exact congrArg y (Fin.ext (by simp; omega))
    · exact congrArg y (Fin.ext (by simp; omega))

/-- The structure maps `σ_{RX}(ω, v) = (s ↦ rot(ω, (v, s)))` of `RX`. -/
def loopσ (m p l : ℕ) (h : m + p = l) (ω : Lev X m) (v : OnePoint (Fin p → ℝ)) : Lev X l :=
  ⟨⟨fun s => rot X m p l h ω (LoopModels.cat p 1 (p + 1) rfl v s),
    (continuous_rot X m p l h).comp (continuous_const.prodMk
      ((LoopModels.continuous_cat p 1 (p + 1) rfl).comp (continuous_const.prodMk continuous_id)))⟩,
    by
      change rot X m p l h ω (LoopModels.cat p 1 (p + 1) rfl v ∞) = _
      induction v using OnePoint.rec <;> rfl⟩

/-- The structure maps of `RX` are continuous. -/
theorem continuous_loopσ (m p l : ℕ) (h : m + p = l) :
    Continuous fun q : Lev X m × OnePoint (Fin p → ℝ) => loopσ X m p l h q.1 q.2 := by
  refine continuous_induced_rng.2 (ContinuousMap.curry ⟨fun r : (Lev X m ×
    OnePoint (Fin p → ℝ)) × OnePoint (Fin 1 → ℝ) =>
      rot X m p l h r.1.1 (LoopModels.cat p 1 (p + 1) rfl r.1.2 r.2), ?_⟩).continuous
  exact (continuous_rot X m p l h).comp ((continuous_fst.comp continuous_fst).prodMk
    ((LoopModels.continuous_cat p 1 (p + 1) rfl).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- The rotated structure maps are associative. -/
theorem loopσ_assoc (n m p k l : ℕ) (h₁ : n + m = k) (h₂ : k + p = l) (ω : Lev X n)
    (a : Fin m → ℝ) (b : Fin p → ℝ) :
    loopσ X k p l h₂ (loopσ X n m k h₁ ω a) b =
      loopσ X n (m + p) l (by omega) ω (Fin.append a b : Fin (m + p) → ℝ) := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    change X.σ (k + 1) p (l + 1) _ (X.σ (n + 1) m (k + 1) _
      (ω.1 (OnePoint.some fun _ => (Fin.append a (fun _ : Fin 1 => Fin.append b s 0) :
        Fin (m + 1) → ℝ) 0))
      (OnePoint.some (Fin.tail (Fin.append a (fun _ : Fin 1 => Fin.append b s 0) :
        Fin (m + 1) → ℝ)))) (OnePoint.some (Fin.tail (Fin.append b s : Fin (p + 1) → ℝ))) =
      X.σ (n + 1) (m + p) (l + 1) _
        (ω.1 (OnePoint.some fun _ => (Fin.append (Fin.append a b) s : Fin (m + p + 1) → ℝ) 0))
        (OnePoint.some (Fin.tail (Fin.append (Fin.append a b) s : Fin (m + p + 1) → ℝ)))
    rw [X.σ_assoc, tail_cat, head_cat]

/-- The prespectrum `RX`, `(RX)ₘ = ΩXₘ₊₁`, with the rotated structure maps. -/
def rSpec : MatrixGroupSpectrum.{u} ℝ natGroup where
  X := Lev X
  base m := ⟨ContinuousMap.const _ (X.base (m + 1)), rfl⟩
  act _ _ ω := ω
  «σ» := loopσ X
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ m p l h := continuous_loopσ X m p l h
  σ_base m p l h v := Subtype.ext (ContinuousMap.ext fun s => rot_base X m p l h _)
  σ_infty m p l h ω := Subtype.ext (ContinuousMap.ext fun s => by
    change rot X m p l h ω (LoopModels.cat p 1 (p + 1) rfl ∞ s) = _
    rfl)
  σ_zero m ω := Subtype.ext (ContinuousMap.ext fun s => by
    change rot X m 0 m rfl ω (LoopModels.cat 0 1 1 rfl (OnePoint.some 0) s) = ω.1 s
    induction s using OnePoint.rec with
    | infty => exact ω.2.symm
    | coe s =>
      change X.σ (m + 1) 0 (m + 1) _ (ω.1 (OnePoint.some _)) (OnePoint.some _) = _
      rw [LoopModels.σ_nil X rfl]
      refine congrArg (fun z => ω.1 (OnePoint.some z)) (funext fun i => ?_)
      rw [Subsingleton.elim i 0, LoopModels.append_cast_apply]
      simp)
  σ_assoc n m p k l h₁ h₂ ω a b := loopσ_assoc X n m p k l h₁ h₂ ω a b
  σ_equivariant m p l h A B C hC ω v := by
    obtain rfl := natGroup_eq_one B
    change loopσ X m p l h ω (OnePoint.map (1 : Matrix (Fin p) (Fin p) ℝ).mulVec v) =
      loopσ X m p l h ω v
    rw [LoopModels.map_one_mulVec]

/-- The map of prespectra `λ^* = σ̃ : X → RX`. -/
def lambdaStarHom : X ⟶ rSpec X where
  f m x := X.adjointStructureMap m 1 x
  continuous_f m := (X.adjointStructureMap m 1).continuous
  f_base m := Subtype.ext (ContinuousMap.ext fun s => X.σ_base m 1 _ rfl s)
  f_act m A x := by
    obtain rfl := natGroup_eq_one A
    rw [X.act_one]
    rfl
  f_σ m p l h x v := Subtype.ext (ContinuousMap.ext fun s => by
    change X.σ l 1 (l + 1) rfl (X.σ m p l h x v) s =
      rot X m p l h (X.adjointStructureMap m 1 x) (LoopModels.cat p 1 (p + 1) rfl v s)
    rw [rot_adjoint]
    induction v using OnePoint.rec with
    | infty =>
      rw [X.σ_infty, X.σ_base]
      exact (X.σ_infty _ _ _ _ _).symm
    | coe v =>
      induction s using OnePoint.rec with
      | infty =>
        rw [X.σ_infty]
        exact (X.σ_infty _ _ _ _ _).symm
      | coe s =>
        rw [X.σ_assoc]
        exact (LoopModels.σ_cast X rfl _ _ x _).symm)

end RSpec

/-- `R` on maps, `ω ↦ f ∘ ω`. -/
def rMap {X Y : MatrixGroupSpectrum.{u} ℝ natGroup} (f : X ⟶ Y) : rSpec X ⟶ rSpec Y where
  f m ω := ⟨(⟨f.f (m + 1), f.continuous_f _⟩ : C(X.X (m + 1), Y.X (m + 1))).comp ω.1, by
    change f.f _ (ω.1 ∞) = _
    rw [ω.2, f.f_base]⟩
  continuous_f m :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  f_base m := Subtype.ext (ContinuousMap.ext fun s => f.f_base _)
  f_act _ _ _ := rfl
  f_σ m p l h ω v := Subtype.ext (ContinuousMap.ext fun s => by
    change f.f (l + 1) (rot X m p l h ω (LoopModels.cat p 1 (p + 1) rfl v s)) =
      rot Y m p l h _ (LoopModels.cat p 1 (p + 1) rfl v s)
    generalize LoopModels.cat p 1 (p + 1) rfl v s = y
    induction y using OnePoint.rec with
    | infty => exact f.f_base _
    | coe y => exact f.f_σ _ _ _ _ _ _)

/-- The functor `R` on prespectra. -/
def rFunctor : MatrixGroupSpectrum.{u} ℝ natGroup ⥤ MatrixGroupSpectrum.{u} ℝ natGroup where
  obj := rSpec
  map := rMap
  map_id _ := LoopModels.hom_ext fun _ => funext fun _ => rfl
  map_comp _ _ := LoopModels.hom_ext fun _ => funext fun _ => rfl

/-- The natural transformation `λ^* : 𝟭 → R`, the adjoint structure maps. -/
def lambdaStar : 𝟭 _ ⟶ rFunctor.{u} where
  app := lambdaStarHom
  naturality _ _ f := LoopModels.hom_ext fun m => funext fun x => Subtype.ext
    (ContinuousMap.ext fun s => (f.f_σ m 1 (m + 1) rfl x s).symm)

/-- Inhabitant: the loop shift `R` of prespectra (`D = N`): `(RX)ₘ = ΩXₘ₊₁`, structure maps
rotating the loop coordinate past the suspension coordinates, `λ^* = σ̃ : X → RX`.
Function spectra are not in the library and no isomorphism with `F_S(F_1S¹, X)` is proved here.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8;
the rotated structure maps are the library's own.
Catalogue: none; auxiliary to ht-con-the-functor-r-and-its-iterates-r-n. -/
def prespectrumShiftedLoop : ShiftedLoopFunctor.{u} natGroup where
  obj := rFunctor
  levelHomeo _ _ := Homeomorph.refl _
  levelHomeo_natural _ _ _ := rfl
  lambdaStar := lambdaStar
  levelHomeo_lambdaStar _ _ _ := rfl
  levelHomeo_act X m A C hC ω s := by
    obtain rfl := natGroup_eq_one C
    exact (X.act_one _ _).symm

/-- Identification: for one suspension coordinate the structure map of `RX` feeds `v` to the loop
and puts `s` last, `σ_{RX}(ω, v)(s) = σ(ω v, s)`.
Catalogue: none; auxiliary to ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem prespectrumShiftedLoop_σ_apply (X : MatrixGroupSpectrum.{u} ℝ natGroup) (m l : ℕ)
    (h : m + 1 = l) (ω : (prespectrumShiftedLoop.obj.obj X).X m) (v s : OnePoint (Fin 1 → ℝ)) :
    ((prespectrumShiftedLoop.obj.obj X).σ m 1 l h ω v).1 s =
      X.σ (m + 1) 1 (l + 1) (by omega) (ω.1 v) s :=
  rot_cat X m 1 l h ω v s

/-- The sphere prespectrum `𝕊 = F_0S⁰`, level `q` the sphere `S^q`. -/
abbrev sphere : MatrixGroupSpectrum.{0} ℝ natGroup :=
  LoopModels.freeSphereObj 0 0

/-- The point of `S⁰ = 𝕊₀` other than the basepoint. -/
abbrev sphereUnit : sphere.X 0 :=
  LoopModels.fUnitMap 0 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))

/-- Non-degeneracy: `λ^* : 𝕊 → R𝕊` sends the non-base point of `S⁰` to a loop other than the
constant one, so `(R𝕊)₀ = ΩS¹` is not a point and `λ^*` is not the zero map.
Catalogue: none; auxiliary to ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem prespectrumShiftedLoop_lambdaStar_ne_base :
    (prespectrumShiftedLoop.lambdaStar.app sphere).f 0 sphereUnit ≠
      (prespectrumShiftedLoop.obj.obj sphere).base 0 := by
  intro e
  have h := congrArg (fun ω : (prespectrumShiftedLoop.obj.obj sphere).X 0 =>
    ω.1 ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) e
  change LoopModels.flevσ 0 1 1 rfl
    (LoopModels.fproj 0 0 0 (Sum.inl (OnePoint.some 0, OnePoint.some 0)))
    (OnePoint.some _) = none at h
  rw [LoopModels.fproj_some le_rfl] at h
  exact Option.some_ne_none _ h

/-- Refusal beside the term: the unrotated structure maps `(ω, v) ↦ (s ↦ σ(ω s, v))` would not
make `λ^* = σ̃` a map of prespectra; that asks `σ(σ(x, v), s) = σ(σ(x, s), v)`, false in the sphere
at `x` the non-base point of `S⁰`, `v = 1`, `s = 2`.
Catalogue: none; auxiliary to ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem unrotated_refused : ¬ ∀ (x : sphere.X 0) (v s : OnePoint (Fin 1 → ℝ)),
    sphere.σ 1 1 2 rfl (sphere.σ 0 1 1 rfl x v) s =
      sphere.σ 1 1 2 rfl (sphere.σ 0 1 1 rfl x s) v := by
  intro H
  have h := H sphereUnit ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
    ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
  change LoopModels.flevσ 1 1 2 rfl (LoopModels.flevσ 0 1 1 rfl
    (LoopModels.fproj 0 0 0 (Sum.inl (OnePoint.some 0, OnePoint.some 0))) (OnePoint.some _))
      (OnePoint.some _) = LoopModels.flevσ 1 1 2 rfl (LoopModels.flevσ 0 1 1 rfl
    (LoopModels.fproj 0 0 0 (Sum.inl (OnePoint.some 0, OnePoint.some 0))) (OnePoint.some _))
      (OnePoint.some _) at h
  rw [LoopModels.fproj_some le_rfl] at h
  have h0 := congrFun (congrArg (fun z => z.1.2) (Option.some_injective _ h)) 0
  norm_num [LoopModels.append_apply] at h0

/-- Maps of reduced telescopes built from continuous stages are continuous. -/
theorem continuous_telescopeMap {A B : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    [∀ n, TopologicalSpace (B n)] {a : ∀ n, A n} {b : ∀ n, B n} {f : ∀ n, C(A n, A (n + 1))}
    {f' : ∀ n, C(B n, B (n + 1))} (g : ∀ n, A n → B n) (hg : ∀ n, g n (a n) = b n)
    (hgf : ∀ n x, g (n + 1) (f n x) = f' n (g n x)) (hc : ∀ n, Continuous (g n)) :
    Continuous (ContinuousMap.ReducedMappingTelescope.map g hg hgf) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun j =>
    continuous_sigmaMk.comp ((hc j).prodMap continuous_id)))

/-- The invariant of stage `0` at time `0`: a point `[0, z, 0]` with `z` off the basepoint is seen,
every other point of the reduced telescope is not. -/
def stageZero {A : ℕ → Type u} (a : ∀ n, A n) : (Σ n, A n × unitInterval) → Option (A 0) :=
  open Classical in fun
  | ⟨0, (z, t)⟩ => if t = 0 ∧ z ≠ a 0 then Option.some z else none
  | ⟨_ + 1, _⟩ => none

/-- `stageZero` respects the relations of the reduced telescope. -/
theorem stageZero_rel {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)] (a : ∀ n, A n)
    (f : ∀ n, C(A n, A (n + 1))) (p q : Σ n, A n × unitInterval)
    (hpq : (∃ n x, p = ⟨n, (x, 1)⟩ ∧ q = ⟨n + 1, (f n x, 0)⟩) ∨
      (p.2.1 = a p.1 ∧ q.2.1 = a q.1)) : stageZero a p = stageZero a q := by
  classical
  have h10 : (1 : unitInterval) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  rcases hpq with ⟨n, c, rfl, rfl⟩ | ⟨h1, h2⟩
  · cases n with
    | zero => simp only [stageZero, ne_eq, h10, false_and, ↓reduceIte]
    | succ k => rfl
  · rcases p with ⟨_ | n, z, t⟩ <;> rcases q with ⟨_ | m, w, s⟩ <;>
      simp_all only [stageZero, ne_eq, not_true_eq_false, and_false, ↓reduceIte]

/-- `stageZero` on the reduced telescope. -/
def stageZeroLift {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)] (a : ∀ n, A n)
    (f : ∀ n, C(A n, A (n + 1))) : ContinuousMap.ReducedMappingTelescope a f → Option (A 0) :=
  Quot.lift (stageZero a) (stageZero_rel a f)

section QSpec

variable (R : ShiftedLoopFunctor.{u} natGroup) (X : MatrixGroupSpectrum.{u} ℝ natGroup)

/-- The level `(QX)ₘ`, the reduced telescope of the `(RʲX)ₘ`. -/
abbrev Tel (m : ℕ) : Type u :=
  ContinuousMap.ReducedMappingTelescope (fun j => ((R.iter j).obj X).base m)
    fun j => ⟨((R.iterLambda j).app X).f m, ((R.iterLambda j).app X).continuous_f m⟩

/-- The stagewise action on the telescope. -/
def telAct (m : ℕ) (A : natGroup m) : Tel R X m → Tel R X m :=
  ContinuousMap.ReducedMappingTelescope.map (fun j => ((R.iter j).obj X).act m A)
    (fun j => ((R.iter j).obj X).act_base m A)
    (fun j x => by exact (((R.iterLambda j).app X).f_act m A x).symm)

/-- The stagewise structure maps of the telescope. -/
def telσ (m p k : ℕ) (h : m + p = k) (w : Tel R X m) (v : OnePoint (Fin p → ℝ)) : Tel R X k :=
  ContinuousMap.ReducedMappingTelescope.map (fun j y => ((R.iter j).obj X).σ m p k h y v)
    (fun j => ((R.iter j).obj X).σ_base m p k h v)
    (fun j x => by exact (((R.iterLambda j).app X).f_σ m p k h x v).symm) w

/-- The stagewise structure maps of the telescope are continuous. -/
theorem continuous_telσ (m p k : ℕ) (h : m + p = k) :
    Continuous fun q : Tel R X m × OnePoint (Fin p → ℝ) => telσ R X m p k h q.1 q.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  have hc : Continuous fun q : Σ j, (((R.iter j).obj X).X m × unitInterval) ×
      OnePoint (Fin p → ℝ) =>
      (Quot.mk _ ⟨q.1, (((R.iter q.1).obj X).σ m p k h q.2.1.1 q.2.2, q.2.1.2)⟩ : Tel R X k) :=
    continuous_sigma fun j => continuous_quot_mk.comp (continuous_sigmaMk.comp
      ((((R.iter j).obj X).continuous_σ m p k h |>.comp ((continuous_fst.comp
        continuous_fst).prodMk continuous_snd)).prodMk (continuous_snd.comp continuous_fst)))
  exact hc.comp (Homeomorph.sigmaProdDistrib).continuous

/-- The prespectrum `QX`, levelwise the reduced telescope of the `(RʲX)ₘ`. -/
def qSpec : MatrixGroupSpectrum.{u} ℝ natGroup where
  X := Tel R X
  base m := Quot.mk _ ⟨0, (((R.iter 0).obj X).base m, 0)⟩
  act := telAct R X
  «σ» := telσ R X
  act_one m w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m)) (((R.iter j).obj X).act_one m y)
  act_mul m A B w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m))
      (((R.iter j).obj X).act_mul m A B y)
  act_base m A := congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : Tel R X m))
    (((R.iter 0).obj X).act_base m A)
  continuous_act m := by
    have : Subsingleton (natGroup m) :=
      ⟨fun a b => (natGroup_eq_one a).trans (natGroup_eq_one b).symm⟩
    have : DiscreteTopology (natGroup m) := Subsingleton.discreteTopology
    refine continuous_prod_of_discrete_left.2 fun A => ?_
    change Continuous (telAct R X m A)
    exact continuous_telescopeMap (fun j => ((R.iter j).obj X).act m A) _ _ fun j =>
      (((R.iter j).obj X).continuous_act m).comp (continuous_const.prodMk continuous_id)
  continuous_σ m p k h := continuous_telσ R X m p k h
  σ_base m p k h v :=
    congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : Tel R X k)) (((R.iter 0).obj X).σ_base m p k h v)
  σ_infty m p k h w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact (congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X k))
      (((R.iter j).obj X).σ_infty m p k h y)).trans
      (Quot.sound (Or.inr ⟨rfl, rfl⟩))
  σ_zero m w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m)) (((R.iter j).obj X).σ_zero m y)
  σ_assoc n m p k l h₁ h₂ w a b := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X l))
      (((R.iter j).obj X).σ_assoc n m p k l h₁ h₂ y a b)
  σ_equivariant n m k h A B C hC w v := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X k))
      (((R.iter j).obj X).σ_equivariant n m k h A B C hC y v)

/-- `ι : X → QX`, the inclusion of the start of the telescope. -/
def qι : X ⟶ qSpec R X where
  f _ x := Quot.mk _ ⟨0, (x, 0)⟩
  continuous_f _ := continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_id.prodMk continuous_const))
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

end QSpec

/-- `Q` on maps, stagewise `Rʲf`. -/
def qMap (R : ShiftedLoopFunctor.{u} natGroup) {X Y : MatrixGroupSpectrum.{u} ℝ natGroup}
    (f : X ⟶ Y) : qSpec R X ⟶ qSpec R Y where
  f m := ContinuousMap.ReducedMappingTelescope.map
      (fun j => ((R.iter j).map f).f m) (fun j => ((R.iter j).map f).f_base m)
      (fun j x => by exact (congrArg (fun φ : (R.iter j).obj X ⟶ (R.iter (j + 1)).obj Y =>
        φ.f m x) ((R.iterLambda j).naturality f)).symm)
  continuous_f m := continuous_telescopeMap _ _ _ fun j => ((R.iter j).map f).continuous_f m
  f_base m := congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : Tel R Y m))
    (((R.iter 0).map f).f_base m)
  f_act m A w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R Y m)) (((R.iter j).map f).f_act m A y)
  f_σ m p k h w v := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R Y k))
      (((R.iter j).map f).f_σ m p k h y v)

/-- The functor `Q`, levelwise the telescope of the `Rʲ`. -/
def qFunctor (R : ShiftedLoopFunctor.{u} natGroup) :
    MatrixGroupSpectrum.{u} ℝ natGroup ⥤ MatrixGroupSpectrum.{u} ℝ natGroup where
  obj := qSpec R
  map := qMap R
  map_id X := LoopModels.hom_ext fun m => funext fun w => by
    obtain ⟨⟨j, y, t⟩⟩ := w
    refine congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m)) ?_
    change ((R.iter j).map (𝟙 X)).f m y = y
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {_ _ Z} f g := LoopModels.hom_ext fun m => funext fun w => by
    obtain ⟨⟨j, y, t⟩⟩ := w
    refine congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R Z m)) ?_
    change ((R.iter j).map (f ≫ g)).f m y = ((R.iter j).map g).f m (((R.iter j).map f).f m y)
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- The natural transformation `ι : 𝟭 → Q`. -/
def qιNat (R : ShiftedLoopFunctor.{u} natGroup) : 𝟭 _ ⟶ qFunctor R where
  app := qι R
  naturality _ _ _ := LoopModels.hom_ext fun _ => funext fun _ => rfl

/-- Inhabitant: the stable replacement `Q = hocolim Rⁿ` of prespectra (`D = N`) over the loop
shift `prespectrumShiftedLoop`: `(QX)ₘ` is the reduced telescope of `Xₘ → (RX)ₘ → (R²X)ₘ → ⋯`
along `(Rʲλ^*)ₘ`, with stagewise structure maps, and `ι : X → QX` the inclusion at the start.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8.
Catalogue: none; auxiliary to ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
def prespectrumStableReplacement : StableReplacement prespectrumShiftedLoop.{u} where
  obj := qFunctor prespectrumShiftedLoop
  ι := qιNat prespectrumShiftedLoop
  levelHomeo _ _ := Homeomorph.refl _
  levelHomeo_ι _ _ _ := rfl
  levelHomeo_natural _ _ _ := rfl
  levelHomeo_σ _ _ _ _ _ := rfl
  levelHomeo_act _ _ _ _ := rfl

/-- The non-base point of `S⁰` is not the basepoint of `𝕊₀ = ((R⁰)𝕊)₀`. -/
theorem sphereUnit_ne_base :
    sphereUnit ≠ ((prespectrumShiftedLoop.iter 0).obj sphere).base 0 := by
  change LoopModels.fproj 0 0 0 (Sum.inl (OnePoint.some 0, OnePoint.some 0)) ≠ none
  rw [LoopModels.fproj_some le_rfl]
  exact Option.some_ne_none _

/-- Non-degeneracy: `ι : 𝕊 → Q𝕊` sends the non-base point of `S⁰` to a point of `(Q𝕊)₀` other
than the basepoint (the stage-zero invariant sees it).
Catalogue: none; auxiliary to ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem prespectrumStableReplacement_ι_ne_base :
    (prespectrumStableReplacement.ι.app sphere).f 0 sphereUnit ≠
      (prespectrumStableReplacement.obj.obj sphere).base 0 := by
  classical
  intro e
  have h : stageZero (fun j => ((prespectrumShiftedLoop.iter j).obj sphere).base 0)
      ⟨0, (sphereUnit, 0)⟩ =
        stageZero (fun j => ((prespectrumShiftedLoop.iter j).obj sphere).base 0)
      ⟨0, (((prespectrumShiftedLoop.iter 0).obj sphere).base 0, 0)⟩ :=
    congrArg (stageZeroLift (fun j => ((prespectrumShiftedLoop.iter j).obj sphere).base 0)
      fun j => ⟨((prespectrumShiftedLoop.iterLambda j).app sphere).f 0,
        ((prespectrumShiftedLoop.iterLambda j).app sphere).continuous_f 0⟩) e
  have hu := sphereUnit_ne_base
  simp only [stageZero, ne_eq, not_true_eq_false, and_false, ↓reduceIte, true_and] at h
  split_ifs at h with hc
  exact hc hu

/-- Refusal beside the term: `ι` puts `X` at the start `[0, x, 0]` of the telescope, not at the end
`[0, x, 1] = [1, σ̃x, 0]` of the first cylinder; at the non-base point of `S⁰` the two differ.
Catalogue: none; auxiliary to ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem prespectrumStableReplacement_ι_ne_end :
    (prespectrumStableReplacement.ι.app sphere).f 0 sphereUnit ≠
      Quot.mk _ ⟨0, (sphereUnit, 1)⟩ := by
  classical
  intro e
  have h : stageZero (fun j => ((prespectrumShiftedLoop.iter j).obj sphere).base 0)
      ⟨0, (sphereUnit, 0)⟩ =
        stageZero (fun j => ((prespectrumShiftedLoop.iter j).obj sphere).base 0)
      ⟨0, (sphereUnit, 1)⟩ :=
    congrArg (stageZeroLift (fun j => ((prespectrumShiftedLoop.iter j).obj sphere).base 0)
      fun j => ⟨((prespectrumShiftedLoop.iterLambda j).app sphere).f 0,
        ((prespectrumShiftedLoop.iterLambda j).app sphere).continuous_f 0⟩) e
  have hu := sphereUnit_ne_base
  have h10 : (1 : unitInterval) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  simp only [stageZero, h10, false_and, ↓reduceIte, true_and] at h
  split_ifs at h with hc
  exact hc hu

end PrespectrumLoopShift

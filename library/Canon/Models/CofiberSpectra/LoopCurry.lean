import Canon.Models.CofiberSpectra.LoopCubes
import Canon.Models.CofiberSpectra.Spectra

namespace LoopSquare

open CategoryTheory Limits

universe u

/-- `levelClass` of a stabilized element, for any admissible indices. -/
theorem levelClass_stabMap (Y : TopSpectrum.{u}) (k : ℤ) {d e : ℕ}
    (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
    (hd' : ((d + 1 : ℕ) : ℤ) = k + ((e + 1 : ℕ) : ℤ)) (he' : (-k).toNat + 2 ≤ e + 1)
    (x : HomotopyGroup (Fin d) (Y.X e) (Y.base e)) :
    CofiberSpectra.levelClass Y k hd' he' (stabMap Y d e x) =
      CofiberSpectra.levelClass Y k hd he x := by
  obtain ⟨i, rfl⟩ : ∃ i, e = (-k).toNat + i + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + i + 2 := by omega
  exact levelClass_stab Y k i hd he hd' he' x

/-- `levelClass` is additive. -/
theorem levelClass_mul (Y : TopSpectrum.{u}) (k : ℤ) {d e : ℕ} [Nonempty (Fin d)]
    (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
    (x y : HomotopyGroup (Fin d) (Y.X e) (Y.base e)) :
    CofiberSpectra.levelClass Y k hd he (x * y) =
      CofiberSpectra.levelClass Y k hd he x + CofiberSpectra.levelClass Y k hd he y := by
  obtain ⟨i, rfl⟩ : ∃ i, e = (-k).toNat + i + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + i + 2 := by omega
  rw [levelClass_eq Y k i hd he, levelClass_eq Y k i hd he, levelClass_eq Y k i hd he]
  exact map_add (ConcreteCategory.hom (colimit.ι (Y.homotopyLevels k) i))
    (Additive.ofMul x) (Additive.ofMul y)

variable {X : TopSpectrum.{u}} (L : CofiberSpectra.LoopSpectrum X) (k : ℤ)

/-- The component at `j` of the naive loop map: `x ↦ [loopMap (ℓₑ)_* x]` in `π̂_{1+k} X`,
`e = (-k)₊ + j + 2`. -/
noncomputable def naiveLoopι (j : ℕ) :
    (L.spectrum.homotopyLevels k).obj j ⟶ X.homotopyGroup (1 + k) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => CofiberSpectra.levelClass X (1 + k) (d := k.toNat + j + 2 + 1)
        (e := (-k).toNat + j + 2) (by omega) (by omega)
        (loopLevelHom L (k.toNat + j) ((-k).toNat + j + 2) (Additive.toMul x))
      map_zero' := by
        have h := levelClass_mul X (1 + k) (d := k.toNat + j + 2 + 1) (e := (-k).toNat + j + 2)
          (by omega) (by omega) 1 1
        rw [one_mul] at h
        refine (congrArg _ (map_one _)).trans ?_
        exact left_eq_add.mp h
      map_add' := fun x y => by
        refine (congrArg _ (map_mul _ (Additive.toMul x) (Additive.toMul y))).trans ?_
        exact levelClass_mul X (1 + k) _ _ _ _ }

/-- The components commute with the stabilizations: the strict level square. -/
theorem naiveLoopι_succ (j : ℕ) :
    (L.spectrum.homotopyLevels k).map (homOfLE (Nat.le_succ j)) ≫ naiveLoopι L k (j + 1) =
      naiveLoopι L k j := by
  ext x
  refine (congrArg (fun z => CofiberSpectra.levelClass X (1 + k) (d := k.toNat + (j + 1) + 2 + 1)
      (e := (-k).toNat + (j + 1) + 2) (by omega) (by omega)
      (loopLevelHom L (k.toNat + (j + 1)) ((-k).toNat + (j + 1) + 2) (Additive.toMul z)))
    (homotopyLevels_map_succ L.spectrum k j x)).trans ?_
  refine (congrArg (CofiberSpectra.levelClass X (1 + k) (d := k.toNat + (j + 1) + 2 + 1)
      (e := (-k).toNat + (j + 1) + 2) (by omega) (by omega))
    (loopMap_stabMap L (d := k.toNat + j + 2) (e := (-k).toNat + j + 2) (Additive.toMul x))).trans
    ?_
  exact levelClass_stabMap X (1 + k) (by omega) (by omega) (by omega) (by omega) _

/-- The cocone on the sequence of `π̂_k(ΩX)` with apex `π̂_{1+k} X`. -/
noncomputable def naiveLoopCocone : Cocone (L.spectrum.homotopyLevels k) where
  pt := X.homotopyGroup (1 + k)
  ι := NatTrans.ofSequence (fun j => naiveLoopι L k j) fun j => by
    rw [Functor.const_obj_map]
    exact (naiveLoopι_succ L k j).trans (Category.comp_id _).symm

/-- The naive loop map `π̂_k(ΩX) → π̂_{1+k} X`, built from the level loop maps. -/
noncomputable def naiveLoopHom : L.spectrum.homotopyGroup k ⟶ X.homotopyGroup (1 + k) :=
  colimit.desc _ (naiveLoopCocone L k)

/-- The naive loop map sends the class of `x ∈ π_d((ΩX)ₑ)` to the class of `loopMap (ℓₑ)_* x`:
the clause of the naive loop statement. -/
theorem naiveLoopHom_levelClass (d e : ℕ) (hd : (d : ℤ) = k + e) (he : (-k).toNat + 2 ≤ e)
    (hd' : ((d + 1 : ℕ) : ℤ) = 1 + k + e) (he' : (-(1 + k)).toNat + 2 ≤ e)
    (x : HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e)) :
    naiveLoopHom L k (CofiberSpectra.levelClass L.spectrum k hd he x) =
      CofiberSpectra.levelClass X (1 + k) hd' he'
      (HomotopyGroup.loopMap (CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩
        (L.level_base e) d x)) := by
  obtain ⟨i, rfl⟩ : ∃ i, e = (-k).toNat + i + 2 := ⟨e - ((-k).toNat + 2), by omega⟩
  obtain rfl : d = k.toNat + i + 2 := by omega
  rw [levelClass_eq L.spectrum k i hd he x]
  refine (ConcreteCategory.congr_hom (colimit.ι_desc (naiveLoopCocone L k) i)
    (Additive.ofMul x)).trans ?_
  rfl

end LoopSquare

namespace LoopCurry

open unitInterval

universe u

variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}

/-- The loop `τ ↦ f(τ, s)` of a map `f : Iᵈ⁺¹ → X` sending `∂Iᵈ⁺¹` to `x`, at `s ∈ Iᵈ`. -/
def slice (f : C((Fin (d + 1) → I), X)) (hf : ∀ y ∈ Cube.boundary (Fin (d + 1)), f y = x)
    (s : (Fin d → I)) : Path x x where
  toFun τ := f (Fin.cons τ s)
  continuous_toFun :=
    f.continuous.comp (Continuous.finCons (A := fun _ => I) continuous_id continuous_const)
  source' := hf _ ⟨0, .inl (Fin.cons_zero _ _)⟩
  target' := hf _ ⟨0, .inr (Fin.cons_zero _ _)⟩

/-- On the boundary of `Iᵈ` the loop `τ ↦ f(τ, s)` is constant. -/
theorem slice_boundary (f : C((Fin (d + 1) → I), X))
    (hf : ∀ y ∈ Cube.boundary (Fin (d + 1)), f y = x) {s : (Fin d → I)}
    (hs : s ∈ Cube.boundary (Fin d)) : slice f hf s = Path.refl x := by
  obtain ⟨j, hj⟩ := hs
  refine Path.ext (funext fun τ => hf _ ⟨j.succ, ?_⟩)
  rw [Fin.cons_succ]
  exact hj

/-- The map `(s, τ) ↦ f(τ, s)` is continuous, so `s ↦ slice f hf s` is continuous. -/
theorem continuous_slice (f : C((Fin (d + 1) → I), X))
    (hf : ∀ y ∈ Cube.boundary (Fin (d + 1)), f y = x) : Continuous (slice f hf) :=
  Path.continuous_uncurry_iff.1
    (f.continuous.comp (Continuous.finCons (A := fun _ => I) continuous_snd continuous_fst))

/-- The cube `s ↦ (τ ↦ q(τ, s))` of `(ΩX, const)` of a cube `q` of `(X, x)`: the inverse of
`GenLoop.loopCube`. -/
def unloopCube (q : GenLoop (Fin (d + 1)) X x) : GenLoop (Fin d) (Path x x) (Path.refl x) :=
  ⟨⟨slice q.1 q.2, continuous_slice q.1 q.2⟩, fun _ hs => slice_boundary q.1 q.2 hs⟩

/-- `unloopCube q` evaluated: `(s, τ) ↦ q(τ, s)`. -/
theorem unloopCube_apply (q : GenLoop (Fin (d + 1)) X x) (s : (Fin d → I)) (τ : I) :
    (unloopCube q).1 s τ = q (Fin.cons τ s) :=
  rfl

/-- `loopCube ∘ unloopCube = id` on cubes. -/
theorem loopCube_unloopCube (q : GenLoop (Fin (d + 1)) X x) :
    GenLoop.loopCube (unloopCube q) = q :=
  GenLoop.ext _ _ fun t => by
    show q (Fin.cons (t 0) (Fin.tail t) : Fin (d + 1) → I) = q t
    rw [Fin.cons_self_tail]

/-- `unloopCube ∘ loopCube = id` on cubes. -/
theorem unloopCube_loopCube (p : GenLoop (Fin d) (Path x x) (Path.refl x)) :
    unloopCube (GenLoop.loopCube p) = p :=
  GenLoop.ext _ _ fun s => Path.ext (funext fun τ => by
    show p.1 (Fin.tail (Fin.cons τ s : (Fin (d + 1) → I))) ((Fin.cons τ s : (Fin (d + 1) → I)) 0) =
      p.1 s τ
    rw [Fin.tail_cons, Fin.cons_zero])

end LoopCurry

namespace LoopCurry

open unitInterval

universe u

variable {X : Type u} [TopologicalSpace X] {x : X} {d : ℕ}

/-- If `s` lies on `∂Iᵈ`, then `(τ, s)` lies on `∂Iᵈ⁺¹`. -/
theorem cons_mem_boundary (τ : I) {s : Fin d → I} (hs : s ∈ Cube.boundary (Fin d)) :
    (Fin.cons τ s : Fin (d + 1) → I) ∈ Cube.boundary (Fin (d + 1)) := by
  obtain ⟨j, hj⟩ := hs
  refine ⟨j.succ, ?_⟩
  rw [Fin.cons_succ]
  exact hj

/-- The stage `y ↦ H(u, y)` of a homotopy rel `∂` between cubes of `(X, x)`. -/
def stage {q q' : GenLoop (Fin (d + 1)) X x}
    (H : q.1.HomotopyRel q'.1 (Cube.boundary (Fin (d + 1)))) (u : I) :
    C(Fin (d + 1) → I, X) :=
  ⟨fun y => H (u, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Each stage of a homotopy rel `∂` sends `∂Iᵈ⁺¹` to `x`. -/
theorem stage_boundary {q q' : GenLoop (Fin (d + 1)) X x}
    (H : q.1.HomotopyRel q'.1 (Cube.boundary (Fin (d + 1)))) (u : I) :
    ∀ y ∈ Cube.boundary (Fin (d + 1)), stage H u y = x :=
  fun y hy => (H.eq_fst u hy).trans (q.2 y hy)

/-- A homotopy `H` rel `∂` from `q` to `q'` gives the homotopy rel `∂`
`(u, s) ↦ (τ ↦ H(u, (τ, s)))` from `unloopCube q` to `unloopCube q'`. -/
def unloopHomotopy {q q' : GenLoop (Fin (d + 1)) X x}
    (H : q.1.HomotopyRel q'.1 (Cube.boundary (Fin (d + 1)))) :
    (unloopCube q).1.HomotopyRel (unloopCube q').1 (Cube.boundary (Fin d)) where
  toFun z := slice (stage H z.1) (stage_boundary H z.1) z.2
  continuous_toFun := Path.continuous_uncurry_iff.1 (H.continuous.comp
    (continuous_fst.fst.prodMk
      (Continuous.finCons (A := fun _ => I) continuous_snd continuous_fst.snd)))
  map_zero_left s := Path.ext (funext fun τ => H.apply_zero (Fin.cons τ s : Fin (d + 1) → I))
  map_one_left s := Path.ext (funext fun τ => H.apply_one (Fin.cons τ s : Fin (d + 1) → I))
  prop' u _ hs := Path.ext (funext fun τ => H.eq_fst u (cons_mem_boundary τ hs))

/-- The inverse of the loop map (2.3) on homotopy classes,
`π_{d+1}(X, x) → π_d(ΩX, const)`, `[q] ↦ [(s ↦ (τ ↦ q(τ, s)))]`. -/
def loopInv : HomotopyGroup (Fin (d + 1)) X x → HomotopyGroup (Fin d) (Path x x) (Path.refl x) :=
  Quotient.map unloopCube fun _ _ ⟨H⟩ => ⟨unloopHomotopy H⟩

/-- `loopInv [q] = [unloopCube q]`: the inverse is defined class by class on cubes. -/
theorem loopInv_mk (q : GenLoop (Fin (d + 1)) X x) :
    loopInv (Quotient.mk _ q) = Quotient.mk _ (unloopCube q) :=
  rfl

/-- `loopMap ∘ loopInv = id`. -/
theorem loopMap_loopInv (c : HomotopyGroup (Fin (d + 1)) X x) :
    HomotopyGroup.loopMap (loopInv c) = c :=
  Quotient.inductionOn c fun q => congrArg (Quotient.mk _) (loopCube_unloopCube q)

/-- `loopInv ∘ loopMap = id`. -/
theorem loopInv_loopMap (c : HomotopyGroup (Fin d) (Path x x) (Path.refl x)) :
    loopInv (HomotopyGroup.loopMap c) = c :=
  Quotient.inductionOn c fun p => congrArg (Quotient.mk _) (unloopCube_loopCube p)

/-- The loop map (2.3) as a bijection `π_d(ΩX, const) ≃ π_{d+1}(X, x)`. -/
def loopMapEquiv :
    HomotopyGroup (Fin d) (Path x x) (Path.refl x) ≃ HomotopyGroup (Fin (d + 1)) X x where
  toFun := HomotopyGroup.loopMap
  invFun := loopInv
  left_inv := loopInv_loopMap
  right_inv := loopMap_loopInv

/-- The statement (2.3): the loop map is bijective. -/
theorem loopMapBijective : CofiberSpectra.LoopMapBijectiveStatement.{u} :=
  fun _ _ a d => (loopMapEquiv (x := a) (d := d)).bijective

end LoopCurry

namespace LoopCurry

open unitInterval

universe u

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

/-- The map `Ωh : ΩA → ΩB`, `γ ↦ h ∘ γ`, of a continuous map `h`, on loops at `a`. -/
def loopSpaceMap (h : C(A, B)) (a : A) : C(Path a a, Path (h a) (h a)) :=
  ⟨fun γ => γ.map h.continuous, Path.continuous_uncurry_iff.1 (h.continuous.comp continuous_eval)⟩

/-- `Ωh` sends the constant loop to the constant loop. -/
theorem loopSpaceMap_refl (h : C(A, B)) (a : A) :
    loopSpaceMap h a (Path.refl a) = Path.refl (h a) :=
  rfl

/-- Naturality of the loop map (2.3) in the space: `h_* ∘ loopMap = loopMap ∘ (Ωh)_*`. -/
theorem transport_loopMap (h : C(A, B)) (a : A) (d : ℕ)
    (c : HomotopyGroup (Fin d) (Path a a) (Path.refl a)) :
    CofiberSpectra.transport h rfl (d + 1) (HomotopyGroup.loopMap c) =
      HomotopyGroup.loopMap
        (CofiberSpectra.transport (loopSpaceMap h a) (loopSpaceMap_refl h a) d c) :=
  Quotient.inductionOn c fun _ => rfl

/-- Naturality of the inverse of the loop map: `(Ωh)_* ∘ loopInv = loopInv ∘ h_*`. -/
theorem transport_loopInv (h : C(A, B)) (a : A) (d : ℕ)
    (c : HomotopyGroup (Fin (d + 1)) A a) :
    CofiberSpectra.transport (loopSpaceMap h a) (loopSpaceMap_refl h a) d (loopInv c) =
      loopInv (CofiberSpectra.transport h rfl (d + 1) c) :=
  Quotient.inductionOn c fun _ => rfl

/-- Cubes homotopic rel `∂` have the same class under the inverse of the loop map. -/
theorem loopInv_eq_of_homotopic {a : A} {d : ℕ} {q q' : GenLoop (Fin (d + 1)) A a}
    (H : GenLoop.Homotopic q q') :
    loopInv (Quotient.mk _ q) = loopInv (Quotient.mk (GenLoop.Homotopic.setoid _ a) q') :=
  congrArg loopInv (Quotient.sound H)

end LoopCurry

namespace LoopSquare

open CategoryTheory Limits

universe u

variable {X : TopSpectrum.{u}} (L : CofiberSpectra.LoopSpectrum X)

/-- A two-sided inverse of a multiplicative map is multiplicative. -/
theorem mul_of_inverse {M N : Type*} [Mul M] [Mul N] (f : M → N) (g : N → M)
    (hf : ∀ a b, f (a * b) = f a * f b) (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b)
    (a b : N) : g (a * b) = g a * g b := by
  rw [← hfg a, ← hfg b, ← hf, hgf, hgf, hgf]

/-- The level inverse `π_{d+1}(Xₑ) → π_d((ΩX)ₑ)`, `y ↦ ℓₑ⁻¹ (loopInv y)`. -/
def levelInv (d e : ℕ) :
    HomotopyGroup (Fin (d + 1)) (X.X e) (X.base e) →
      HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e) :=
  fun y => levelInvMap L e (LoopCurry.loopInv y)

/-- The level loop map after the level inverse is the identity. -/
theorem loopMap_levelInv (d e : ℕ) (y : HomotopyGroup (Fin (d + 1)) (X.X e) (X.base e)) :
    HomotopyGroup.loopMap (CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩
      (L.level_base e) d
      (levelInv L d e y)) = y := by
  unfold levelInv
  rw [transport_levelInvMap, LoopCurry.loopMap_loopInv]

/-- The level inverse after the level loop map is the identity. -/
theorem levelInv_loopMap (d e : ℕ)
    (x : HomotopyGroup (Fin d) (L.spectrum.X e) (L.spectrum.base e)) :
    levelInv L d e (HomotopyGroup.loopMap
      (CofiberSpectra.transport ⟨L.level e, L.continuous_level e⟩ (L.level_base e) d x)) = x := by
  unfold levelInv
  rw [LoopCurry.loopInv_loopMap, levelInvMap_transport]

/-- The level inverse is multiplicative. -/
theorem levelInv_mul (d e : ℕ) (a b : HomotopyGroup (Fin (d + 2 + 1)) (X.X e) (X.base e)) :
    levelInv L (d + 2) e (a * b) = levelInv L (d + 2) e a * levelInv L (d + 2) e b :=
  mul_of_inverse (loopLevelHom L d e) (levelInv L (d + 2) e) (map_mul (loopLevelHom L d e))
    (levelInv_loopMap L (d + 2) e) (loopMap_levelInv L (d + 2) e) a b

/-- The level inverses commute with the stabilizations. -/
theorem levelInv_stabMap (d e : ℕ) (y : HomotopyGroup (Fin (d + 1)) (X.X e) (X.base e)) :
    levelInv L (d + 1) (e + 1) (stabMap X (d + 1) e y) =
      stabMap L.spectrum d e (levelInv L d e y) := by
  have h := loopMap_stabMap L (levelInv L d e y)
  rw [loopMap_levelInv] at h
  rw [← h, levelInv_loopMap]

end LoopSquare

import Canon.Lemmas.Soergel.Normalisation
import Mathlib.Tactic.Module

/-!
# Minimal complexes for the powers of a crossing

The Rouquier complex of the braid word `σ_i^m`, in the normalisation of Hogancamp and Mellit,
is homotopy equivalent to a complex `B → B → ⋯ → B → R` with `m` copies of the Soergel
bimodule `B = R ⊗_{R^s} R`, whose maps are alternately `x_i ⊗ 1 - 1 ⊗ x_i` and
`x_i ⊗ 1 - 1 ⊗ x_j` and end with the multiplication.  This file contains

* `Soergel.BimoduleComplex.Retract`: strong deformation retractions of complexes of graded
  bimodules, and their behaviour under twisted direct sums (`Retract.twistLeft`,
  `Retract.twistRight`);
* `Soergel.BimoduleComplex.shiftHom` and `Soergel.BimoduleComplex.Bfun.map`: the maps induced
  on shifts and on the models of the tensor product with a Soergel bimodule;
* `Soergel.BimoduleComplex.Tower` and `Soergel.BimoduleComplex.minimalTower`: the minimal
  complexes, built by attaching one Soergel bimodule at a time to the explicit models of
  `Canon.Lemmas.Soergel.Model`, with the formulas for their maps and parities.

The homotopy equivalence with the Rouquier complex is in `Canon.Lemmas.Soergel.MinimalEquiv`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The left action of the polynomial ring on a complex of graded bimodules, as a module
structure; it is only used to verify identities between operators built from the left
multiplications by the variables. -/
@[reducible] def lmod (Y : BimoduleComplex k n) : Module (MvPolynomial (Fin n) k) Y.carrier :=
  Module.compHom Y.carrier (lact Y).toRingHom

attribute [local instance] lmod

/-- The left multiplication by a variable is the scalar multiplication by that variable. -/
theorem xl_eq_smul (Y : BimoduleComplex k n) (i : Fin n) (y : Y.carrier) :
    Y.xl i y = (MvPolynomial.X i : MvPolynomial (Fin n) k) • y := by
  change Y.xl i y = lact Y (MvPolynomial.X i) y
  rw [lact, polyAct_X]

/-- A strong deformation retraction of a complex of graded bimodules `M` onto `N`: an inclusion
and a projection which are chain maps of bimodules with `proj ∘ incl = 1`, and a bimodule
homotopy `h` with `incl ∘ proj - 1 = d h + h d`, subject to the side conditions `proj ∘ h = 0`,
`h ∘ incl = 0` and `h ∘ h = 0`. -/
structure Retract (M N : BimoduleComplex k n) where
  /-- The inclusion of the retract. -/
  incl : N.carrier →ₗ[k] M.carrier
  /-- The projection onto the retract. -/
  proj : M.carrier →ₗ[k] N.carrier
  /-- The homotopy. -/
  h : M.carrier →ₗ[k] M.carrier
  hincl : IsBimodHom N M 0 0 incl
  hproj : IsBimodHom M N 0 0 proj
  hh : IsBimodHom M M 0 (-1) h
  incl_d : ∀ x, incl (N.d x) = M.d (incl x)
  proj_d : ∀ m, proj (M.d m) = N.d (proj m)
  proj_incl : ∀ x, proj (incl x) = x
  incl_proj : ∀ m, incl (proj m) - m = M.d (h m) + h (M.d m)
  proj_h : ∀ m, proj (h m) = 0
  h_incl : ∀ x, h (incl x) = 0
  h_h : ∀ m, h (h m) = 0

namespace Retract

variable {M N P : BimoduleComplex k n}

/-- A strong deformation retraction is a homotopy equivalence. -/
def toHtpyData (r : Retract M N) : HtpyData M N where
  f := r.proj
  g := r.incl
  h := r.h
  h' := 0
  hf := r.hproj
  hg := r.hincl
  hh := r.hh
  hh' := IsBimodHom.zero N N 0 (-1)
  f_d := r.proj_d
  g_d := r.incl_d
  gf := r.incl_proj
  fg x := by simp [r.proj_incl]

/-- A strong deformation retraction gives a homotopy equivalence. -/
theorem htpyEquiv (r : Retract M N) : HtpyEquiv M N := ⟨r.toHtpyData⟩

/-- The identity retraction. -/
def refl (M : BimoduleComplex k n) : Retract M M where
  incl := LinearMap.id
  proj := LinearMap.id
  h := 0
  hincl := IsBimodHom.id M
  hproj := IsBimodHom.id M
  hh := IsBimodHom.zero M M 0 (-1)
  incl_d _ := rfl
  proj_d _ := rfl
  proj_incl _ := rfl
  incl_proj m := by simp
  proj_h _ := rfl
  h_incl _ := rfl
  h_h _ := rfl

/-- An isomorphism of complexes of graded bimodules, as a retraction. -/
def ofEquiv (e : M.carrier ≃ₗ[k] N.carrier) (he : IsBimodHom M N 0 0 e.toLinearMap)
    (hd : ∀ m, e (M.d m) = N.d (e m)) : Retract M N where
  incl := e.symm.toLinearMap
  proj := e.toLinearMap
  h := 0
  hincl := IsBimodHom.symm e he
  hproj := he
  hh := IsBimodHom.zero M M 0 (-1)
  incl_d x := by
    apply e.injective
    simp [hd]
  proj_d := hd
  proj_incl x := by simp
  incl_proj m := by simp
  proj_h _ := by simp
  h_incl _ := rfl
  h_h _ := rfl

/-- The composite of two retractions. -/
def trans (r : Retract M N) (s : Retract N P) : Retract M P where
  incl := r.incl ∘ₗ s.incl
  proj := s.proj ∘ₗ r.proj
  h := r.h + r.incl ∘ₗ s.h ∘ₗ r.proj
  hincl := (r.hincl.comp s.hincl).congr_deg (by simp) (by simp)
  hproj := (s.hproj.comp r.hproj).congr_deg (by simp) (by simp)
  hh := r.hh.add ((r.hincl.comp (s.hh.comp r.hproj)).congr_deg (by simp) (by simp))
  incl_d x := by simp [r.incl_d, s.incl_d]
  proj_d m := by simp [r.proj_d, s.proj_d]
  proj_incl x := by simp [r.proj_incl, s.proj_incl]
  incl_proj m := by
    have h1 := r.incl_proj m
    have h2 := congrArg r.incl (s.incl_proj (r.proj m))
    simp only [map_sub, map_add, r.incl_d, ← r.proj_d] at h2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add]
    have : r.incl (s.incl (s.proj (r.proj m))) - m =
        (r.incl (s.incl (s.proj (r.proj m))) - r.incl (r.proj m)) + (r.incl (r.proj m) - m) := by
      abel
    rw [this, h2, h1]
    abel
  proj_h m := by simp [r.proj_h, r.proj_incl, s.proj_h]
  h_incl x := by simp [r.h_incl, r.proj_incl, s.h_incl]
  h_h m := by simp [r.h_h, r.h_incl, r.proj_h, r.proj_incl, s.h_h]

end Retract

namespace twist

variable {M N P : BimoduleComplex k n} {φ : TwistMap M N}

/-- The projection of a twisted direct sum onto its first summand is a homogeneous bimodule
map. -/
theorem fst_isBimodHom : IsBimodHom (twist M N φ) M 0 0 fst :=
  fst_isRHom.isBimodHom fun _ _ => rfl

/-- The projection of a twisted direct sum onto its second summand is a homogeneous bimodule
map. -/
theorem snd_isBimodHom : IsBimodHom (twist M N φ) N 0 0 snd :=
  snd_isRHom.isBimodHom fun _ _ => rfl

/-- The inclusion of the first summand of a twisted direct sum is a homogeneous bimodule
map. -/
theorem inl_isBimodHom : IsBimodHom M (twist M N φ) 0 0 inl :=
  inl_isRHom.isBimodHom fun i m => by
    refine ext ?_ ?_
    · rw [fst_xl, fst_inl, fst_inl]
    · rw [snd_xl, snd_inl, snd_inl, map_zero]

/-- The inclusion of the second summand of a twisted direct sum is a homogeneous bimodule
map. -/
theorem inr_isBimodHom : IsBimodHom N (twist M N φ) 0 0 inr :=
  inr_isRHom.isBimodHom fun i m => by
    refine ext ?_ ?_
    · rw [fst_xl, fst_inr, fst_inr, map_zero]
    · rw [snd_xl, snd_inr, snd_inr]

end twist

namespace Retract

variable {K X X' Z : BimoduleComplex k n}

/-- A retraction of the second summand of a twisted direct sum induces a retraction of the
twisted direct sum, the twisting map being composed with the projection. -/
def twistRight (r : Retract X X') (φ : TwistMap K X) (φ' : TwistMap K X')
    (hφ : ∀ m, φ'.toFun m = r.proj (φ.toFun m)) : Retract (twist K X φ) (twist K X' φ') where
  incl := LinearMap.prod twist.fst (r.incl ∘ₗ twist.snd + r.h ∘ₗ φ.toFun ∘ₗ twist.fst)
  proj := LinearMap.prod twist.fst (r.proj ∘ₗ twist.snd)
  h := LinearMap.prod 0 (r.h ∘ₗ twist.snd)
  hincl :=
    { xl := fun i m => twist.ext rfl (by
        change r.incl (X'.xl i (twist.snd m)) + r.h (φ.toFun (K.xl i (twist.fst m))) =
          X.xl i (r.incl (twist.snd m) + r.h (φ.toFun (twist.fst m)))
        rw [r.hincl.xl, φ.isBimodHom.xl, r.hh.xl, map_add])
      xr := fun i m => twist.ext rfl (by
        change r.incl (X'.xr i (twist.snd m)) + r.h (φ.toFun (K.xr i (twist.fst m))) =
          X.xr i (r.incl (twist.snd m) + r.h (φ.toFun (twist.fst m)))
        rw [r.hincl.xr, φ.isBimodHom.xr, r.hh.xr, map_add])
      mem := fun p q m hm => by
        have h0 : twist.fst m ∈ K.piece (p + 0) (q + 0) := by
          rw [add_zero, add_zero]
          exact hm.1
        have h1 := r.hincl.mem p q _ hm.2
        have h2 := r.hh.mem _ _ _ (φ.isBimodHom.mem p q _ hm.1)
        have e : q + 1 + -1 = q + 0 := by ring
        rw [e, add_zero (p + 0)] at h2
        exact ⟨h0, add_mem h1 h2⟩ }
  hproj :=
    { xl := fun i m => twist.ext rfl (by
        change r.proj (X.xl i (twist.snd m)) = X'.xl i (r.proj (twist.snd m))
        rw [r.hproj.xl])
      xr := fun i m => twist.ext rfl (by
        change r.proj (X.xr i (twist.snd m)) = X'.xr i (r.proj (twist.snd m))
        rw [r.hproj.xr])
      mem := fun p q m hm => by
        have h0 : twist.fst m ∈ K.piece (p + 0) (q + 0) := by
          rw [add_zero, add_zero]
          exact hm.1
        exact ⟨h0, r.hproj.mem p q _ hm.2⟩ }
  hh :=
    { xl := fun i m => twist.ext (by
        change (0 : K.carrier) = K.xl i 0
        rw [map_zero]) (by
        change r.h (X.xl i (twist.snd m)) = X.xl i (r.h (twist.snd m))
        rw [r.hh.xl])
      xr := fun i m => twist.ext (by
        change (0 : K.carrier) = K.xr i 0
        rw [map_zero]) (by
        change r.h (X.xr i (twist.snd m)) = X.xr i (r.h (twist.snd m))
        rw [r.hh.xr])
      mem := fun p q m hm => ⟨zero_mem _, r.hh.mem p q _ hm.2⟩ }
  incl_d x := twist.ext rfl (by
    change r.incl (φ'.toFun (twist.fst x) + X'.d (twist.snd x)) +
        r.h (φ.toFun (K.d (twist.fst x))) =
      φ.toFun (twist.fst x) + X.d (r.incl (twist.snd x) + r.h (φ.toFun (twist.fst x)))
    have h1 := r.incl_proj (φ.toFun (twist.fst x))
    have h2 := φ.anti (twist.fst x)
    rw [map_add, hφ, r.incl_d, map_add, eq_neg_of_add_eq_zero_left h2, map_neg,
      eq_add_of_sub_eq h1]
    abel)
  proj_d m := twist.ext rfl (by
    change r.proj (φ.toFun (twist.fst m) + X.d (twist.snd m)) =
      φ'.toFun (twist.fst m) + X'.d (r.proj (twist.snd m))
    rw [map_add, hφ, r.proj_d])
  proj_incl x := twist.ext rfl (by
    change r.proj (r.incl (twist.snd x) + r.h (φ.toFun (twist.fst x))) = twist.snd x
    rw [map_add, r.proj_incl, r.proj_h, add_zero])
  incl_proj m := twist.ext (by
    change twist.fst m - twist.fst m = K.d 0 + 0
    rw [map_zero, sub_self, add_zero]) (by
    change r.incl (r.proj (twist.snd m)) + r.h (φ.toFun (twist.fst m)) - twist.snd m =
      (φ.toFun 0 + X.d (r.h (twist.snd m))) +
        r.h (φ.toFun (twist.fst m) + X.d (twist.snd m))
    have h1 := r.incl_proj (twist.snd m)
    rw [map_zero, zero_add, map_add, eq_add_of_sub_eq h1]
    abel)
  proj_h m := twist.ext rfl (by
    change r.proj (r.h (twist.snd m)) = 0
    rw [r.proj_h])
  h_incl x := twist.ext rfl (by
    change r.h (r.incl (twist.snd x) + r.h (φ.toFun (twist.fst x))) = 0
    rw [map_add, r.h_incl, r.h_h, add_zero])
  h_h m := twist.ext rfl (by
    change r.h (r.h (twist.snd m)) = 0
    rw [r.h_h])

/-- A retraction of the first summand of a twisted direct sum induces a retraction of the
twisted direct sum, the twisting map being composed with the inclusion. -/
def twistLeft (r : Retract Z K) (G : TwistMap Z X) (G' : TwistMap K X)
    (hG : ∀ m, G'.toFun m = G.toFun (r.incl m)) : Retract (twist Z X G) (twist K X G') where
  incl := LinearMap.prod (r.incl ∘ₗ twist.fst) twist.snd
  proj := LinearMap.prod (r.proj ∘ₗ twist.fst) (twist.snd + G.toFun ∘ₗ r.h ∘ₗ twist.fst)
  h := LinearMap.prod (r.h ∘ₗ twist.fst) 0
  hincl :=
    { xl := fun i m => twist.ext (by
        change r.incl (K.xl i (twist.fst m)) = Z.xl i (r.incl (twist.fst m))
        rw [r.hincl.xl]) rfl
      xr := fun i m => twist.ext (by
        change r.incl (K.xr i (twist.fst m)) = Z.xr i (r.incl (twist.fst m))
        rw [r.hincl.xr]) rfl
      mem := fun p q m hm => by
        have h0 : twist.snd m ∈ X.piece (p + 0) (q + 0) := by
          rw [add_zero, add_zero]
          exact hm.2
        exact ⟨r.hincl.mem p q _ hm.1, h0⟩ }
  hproj :=
    { xl := fun i m => twist.ext (by
        change r.proj (Z.xl i (twist.fst m)) = K.xl i (r.proj (twist.fst m))
        rw [r.hproj.xl]) (by
        change X.xl i (twist.snd m) + G.toFun (r.h (Z.xl i (twist.fst m))) =
          X.xl i (twist.snd m + G.toFun (r.h (twist.fst m)))
        rw [r.hh.xl, G.isBimodHom.xl, map_add])
      xr := fun i m => twist.ext (by
        change r.proj (Z.xr i (twist.fst m)) = K.xr i (r.proj (twist.fst m))
        rw [r.hproj.xr]) (by
        change X.xr i (twist.snd m) + G.toFun (r.h (Z.xr i (twist.fst m))) =
          X.xr i (twist.snd m + G.toFun (r.h (twist.fst m)))
        rw [r.hh.xr, G.isBimodHom.xr, map_add])
      mem := fun p q m hm => by
        have h0 : twist.snd m ∈ X.piece (p + 0) (q + 0) := by
          rw [add_zero, add_zero]
          exact hm.2
        have h2 := G.isBimodHom.mem _ _ _ (r.hh.mem p q _ hm.1)
        have e : q + -1 + 1 = q + 0 := by ring
        rw [e, add_zero (p + 0)] at h2
        exact ⟨r.hproj.mem p q _ hm.1, add_mem h0 h2⟩ }
  hh :=
    { xl := fun i m => twist.ext (by
        change r.h (Z.xl i (twist.fst m)) = Z.xl i (r.h (twist.fst m))
        rw [r.hh.xl]) (by
        change (0 : X.carrier) = X.xl i 0
        rw [map_zero])
      xr := fun i m => twist.ext (by
        change r.h (Z.xr i (twist.fst m)) = Z.xr i (r.h (twist.fst m))
        rw [r.hh.xr]) (by
        change (0 : X.carrier) = X.xr i 0
        rw [map_zero])
      mem := fun p q m hm => ⟨r.hh.mem p q _ hm.1, zero_mem _⟩ }
  incl_d x := twist.ext (by
    change r.incl (K.d (twist.fst x)) = Z.d (r.incl (twist.fst x))
    rw [r.incl_d]) (by
    change G'.toFun (twist.fst x) + X.d (twist.snd x) =
      G.toFun (r.incl (twist.fst x)) + X.d (twist.snd x)
    rw [hG])
  proj_d m := twist.ext (by
    change r.proj (Z.d (twist.fst m)) = K.d (r.proj (twist.fst m))
    rw [r.proj_d]) (by
    change G.toFun (twist.fst m) + X.d (twist.snd m) + G.toFun (r.h (Z.d (twist.fst m))) =
      G'.toFun (r.proj (twist.fst m)) + X.d (twist.snd m + G.toFun (r.h (twist.fst m)))
    have h1 := r.incl_proj (twist.fst m)
    have h2 := G.anti (r.h (twist.fst m))
    rw [hG, eq_add_of_sub_eq h1, map_add, map_add, map_add,
      eq_neg_of_add_eq_zero_left h2]
    abel)
  proj_incl x := twist.ext (by
    change r.proj (r.incl (twist.fst x)) = twist.fst x
    rw [r.proj_incl]) (by
    change twist.snd x + G.toFun (r.h (r.incl (twist.fst x))) = twist.snd x
    rw [r.h_incl, map_zero, add_zero])
  incl_proj m := twist.ext (by
    change r.incl (r.proj (twist.fst m)) - twist.fst m =
      Z.d (r.h (twist.fst m)) + r.h (Z.d (twist.fst m))
    exact r.incl_proj _) (by
    change twist.snd m + G.toFun (r.h (twist.fst m)) - twist.snd m =
      (G.toFun (r.h (twist.fst m)) + X.d 0) + 0
    rw [map_zero]
    abel)
  proj_h m := twist.ext (by
    change r.proj (r.h (twist.fst m)) = 0
    rw [r.proj_h]) (by
    change (0 : X.carrier) + G.toFun (r.h (r.h (twist.fst m))) = 0
    rw [r.h_h, map_zero, add_zero])
  h_incl x := twist.ext (by
    change r.h (r.incl (twist.fst x)) = 0
    rw [r.h_incl]) rfl
  h_h m := twist.ext (by
    change r.h (r.h (twist.fst m)) = 0
    rw [r.h_h]) rfl

end Retract

/-- A linear map between two complexes, regarded as a map between their shifts. -/
def shiftHom {M N : BimoduleComplex k n} (f : M.carrier →ₗ[k] N.carrier) (a b : ℤ) :
    (M.shift a b).carrier →ₗ[k] (N.shift a b).carrier :=
  shiftIn a b N ∘ₗ f ∘ₗ shiftOut a b M

/-- A homogeneous bimodule map stays one between the shifted complexes. -/
theorem IsBimodHom.shiftHom {M N : BimoduleComplex k n} {c e : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N c e f) (a b : ℤ) :
    IsBimodHom (M.shift a b) (N.shift a b) c e (BimoduleComplex.shiftHom f a b) where
  xl := hf.xl
  xr := hf.xr
  mem p q m hm := by
    have h : f m ∈ N.piece (p - a + c) (q - b + e) := hf.mem (p - a) (q - b) m hm
    have e1 : p - a + c = p + c - a := by ring
    have e2 : q - b + e = q + e - b := by ring
    rw [e1, e2] at h
    exact h

/-- A twisting map, regarded as a map between the shifted complexes, anticommutes with the
differentials. -/
theorem TwistMap.shiftHom_anti {M N : BimoduleComplex k n} (φ : TwistMap M N) (a b : ℤ)
    (z : (M.shift a b).carrier) :
    shiftHom φ.toFun a b ((M.shift a b).d z) + (N.shift a b).d (shiftHom φ.toFun a b z) = 0 := by
  change φ.toFun (((b.negOnePow : ℤ) : k) • M.d (shiftOut a b M z)) +
    ((b.negOnePow : ℤ) : k) • N.d (φ.toFun (shiftOut a b M z)) = 0
  rw [map_smul, ← smul_add, φ.anti, smul_zero]

section Functor

variable (i j : Fin n) {A X : BimoduleComplex k n}

/-- The map induced by a linear map on the models of the tensor products with a Soergel
bimodule. -/
def Bfun.map (f : A.carrier →ₗ[k] X.carrier) :
    (Bfun i j A).carrier →ₗ[k] (Bfun i j X).carrier :=
  f.prodMap f

/-- The induced map acts by `f` on the coefficient of `1 ⊗ 1`. -/
theorem Bfun.fst_map (f : A.carrier →ₗ[k] X.carrier) (u : (Bfun i j A).carrier) :
    Bfun.fst (Bfun.map i j f u) = f (Bfun.fst u) := rfl

/-- The induced map acts by `f` on the coefficient of `x_i ⊗ 1`. -/
theorem Bfun.snd_map (f : A.carrier →ₗ[k] X.carrier) (u : (Bfun i j A).carrier) :
    Bfun.snd (Bfun.map i j f u) = f (Bfun.snd u) := rfl

/-- The map induced by a homogeneous bimodule map on the models of the tensor product with a
Soergel bimodule is a homogeneous bimodule map. -/
theorem Bfun.map_isBimodHom {a b : ℤ} {f : A.carrier →ₗ[k] X.carrier}
    (hf : IsBimodHom A X a b f) : IsBimodHom (Bfun i j A) (Bfun i j X) a b (Bfun.map i j f) where
  xl p u := by
    refine Bfun.ext ?_ ?_
    · rw [Bfun.fst_map, Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_map, Bfun.snd_map]
      simp only [map_add, map_smul, map_sub, map_neg, hf.xl]
    · rw [Bfun.snd_map, Bfun.snd_xl, Bfun.snd_xl, Bfun.fst_map, Bfun.snd_map]
      simp only [map_add, map_smul, hf.xl]
  xr p u := by
    refine Bfun.ext ?_ ?_
    · rw [Bfun.fst_map, Bfun.fst_xr, Bfun.fst_xr, Bfun.fst_map, hf.xr]
    · rw [Bfun.snd_map, Bfun.snd_xr, Bfun.snd_xr, Bfun.snd_map, hf.xr]
  mem p q u hu := by
    have h1 := hf.mem _ _ _ hu.1
    have h2 := hf.mem _ _ _ hu.2
    have e1 : p + 1 + a = p + a + 1 := by ring
    have e2 : p - 1 + a = p + a - 1 := by ring
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩

end Functor

section Tower

variable (i j : Fin n)

/-- The model of the multiplication map `(R ⊗_{R^s} R) ⊗ X → X` in the normalisation of
Hogancamp and Mellit, on the explicit model of the tensor product with a Soergel bimodule. -/
def fhMap (X : BimoduleComplex k n) : TwistMap (Bfun i j (X.shift 1 (-1))) X where
  toFun := shiftOut 1 (-1) X ∘ₗ (Bfun.fst + (X.shift 1 (-1)).xl i ∘ₗ Bfun.snd)
  isBimodHom := (((shiftOut_isRHom 1 (-1) X).comp (Bfun.fst_isRHom.add
    (((IsRHom.xl _ i).comp Bfun.snd_isRHom).congr_deg (by norm_num) (by norm_num)))).congr_deg
      (by norm_num) (by norm_num)).isBimodHom (fun p u => by
    change Bfun.fst ((Bfun i j (X.shift 1 (-1))).xl p u) +
        (X.shift 1 (-1)).xl i (Bfun.snd ((Bfun i j (X.shift 1 (-1))).xl p u)) =
      (X.shift 1 (-1)).xl p (Bfun.fst u + (X.shift 1 (-1)).xl i (Bfun.snd u))
    rw [Bfun.fst_xl, Bfun.snd_xl]
    simp only [map_add, map_smul, (X.shift 1 (-1)).xl_comm_apply i p, smul_add, smul_sub,
      smul_neg]
    abel)
  anti u := by
    change shiftOut 1 (-1) X (Bfun.fst ((Bfun i j (X.shift 1 (-1))).d u) +
        (X.shift 1 (-1)).xl i (Bfun.snd ((Bfun i j (X.shift 1 (-1))).d u))) +
      X.d (shiftOut 1 (-1) X (Bfun.fst u + (X.shift 1 (-1)).xl i (Bfun.snd u))) = 0
    rw [Bfun.fst_d, Bfun.snd_d]
    simp only [map_add, shiftOut_xl, shiftOut_d, Int.negOnePow_neg, Int.negOnePow_one,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul, map_neg,
      X.d_xl_apply]
    abel

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_i` commutes with the right multiplications. -/
theorem bfunOp_xr (Y : BimoduleComplex k n) (p : Fin n) (u : Y.carrier × Y.carrier) :
    bfunOp i j Y ((Y.xr p).prodMap (Y.xr p) u) = (Y.xr p).prodMap (Y.xr p) (bfunOp i j Y u) := by
  refine Prod.ext ?_ ?_ <;> simp [bfunOp, Y.xl_xr_comm_apply]

/-- The componentwise left multiplications commute with the componentwise right
multiplications. -/
theorem prodMap_xl_xr (Y : BimoduleComplex k n) (p r : Fin n) (u : Y.carrier × Y.carrier) :
    (Y.xl p).prodMap (Y.xl p) ((Y.xr r).prodMap (Y.xr r) u) =
      (Y.xr r).prodMap (Y.xr r) ((Y.xl p).prodMap (Y.xl p) u) := by
  refine Prod.ext ?_ ?_ <;> simp [Y.xl_xr_comm_apply]

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_i` on the model of the tensor product with a Soergel
bimodule, as a map which raises the internal degree by two. -/
theorem bfunOp_isRHom (Y : BimoduleComplex k n) :
    IsRHom (Bfun i j (Y.shift 2 (-1))) (Bfun i j Y) 0 1 (bfunOp i j Y) where
  xr p u := bfunOp_xr i j Y p u
  mem p q u hu := by
    have h1 : u.1 ∈ Y.piece (p + 1 - 2) (q - -1) := hu.1
    have h2 : u.2 ∈ Y.piece (p - 1 - 2) (q - -1) := hu.2
    have e1 : p + 1 - 2 + 2 = p + 0 + 1 := by ring
    have e2 : p - 1 - 2 + 2 + 2 = p + 0 + 1 := by ring
    have e3 : p + 1 - 2 = p + 0 - 1 := by ring
    have e4 : p - 1 - 2 + 2 = p + 0 - 1 := by ring
    have e5 : q - -1 = q + 1 := by ring
    have h3 := Y.xl_mem i _ _ _ h1
    have h4 := Y.xl_mem i _ _ _ (Y.xl_mem j _ _ _ h2)
    have h5 := Y.xl_mem j _ _ _ h2
    rw [e1, e5] at h3
    rw [e2, e5] at h4
    rw [e4, e5] at h5
    rw [e3, e5] at h1
    exact ⟨sub_mem (neg_mem h3) h4, add_mem h1 h5⟩

/-- The componentwise multiplication by a variable on the model of the tensor product with a
Soergel bimodule, as a map which raises the internal degree by two. -/
theorem prodMap_xl_isRHom (Y : BimoduleComplex k n) (p : Fin n) :
    IsRHom (Bfun i j (Y.shift 2 (-1))) (Bfun i j Y) 0 1 ((Y.xl p).prodMap (Y.xl p)) where
  xr r u := prodMap_xl_xr Y p r u
  mem a q u hu := by
    have h1 : u.1 ∈ Y.piece (a + 1 - 2) (q - -1) := hu.1
    have h2 : u.2 ∈ Y.piece (a - 1 - 2) (q - -1) := hu.2
    have e1 : a + 1 - 2 + 2 = a + 0 + 1 := by ring
    have e2 : a - 1 - 2 + 2 = a + 0 - 1 := by ring
    have e5 : q - -1 = q + 1 := by ring
    have h3 := Y.xl_mem p _ _ _ h1
    have h4 := Y.xl_mem p _ _ _ h2
    rw [e1, e5] at h3
    rw [e2, e5] at h4
    exact ⟨h3, h4⟩

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_j` on the model of the tensor product with a Soergel
bimodule: the composite of the multiplication and the unit. -/
def upsOp (Y : BimoduleComplex k n) : Y.carrier × Y.carrier →ₗ[k] Y.carrier × Y.carrier :=
  bfunOp i j Y + (Y.xl i).prodMap (Y.xl i) - (Y.xl j).prodMap (Y.xl j)

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_j` commutes with the right multiplications and raises the
internal degree by two. -/
theorem upsOp_isRHom (Y : BimoduleComplex k n) :
    IsRHom (Bfun i j (Y.shift 2 (-1))) (Bfun i j Y) 0 1 (upsOp i j Y) :=
  ((bfunOp_isRHom i j Y).add (prodMap_xl_isRHom i j Y i)).sub (prodMap_xl_isRHom i j Y j)

/-- The operators `x_i ⊗ 1 - 1 ⊗ x_j` and `x_i ⊗ 1 - 1 ⊗ x_i` commute. -/
theorem upsOp_commute_bfunOp (Y : BimoduleComplex k n) :
    Commute (upsOp i j Y) (bfunOp i j Y) :=
  ((Commute.refl _).add_left (bfunOp_commute i j i Y)).sub_left (bfunOp_commute i j j Y)

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_j` commutes with the componentwise left multiplications. -/
theorem upsOp_commute_prodMap (Y : BimoduleComplex k n) (p : Fin n) :
    Commute (upsOp i j Y) ((Y.xl p).prodMap (Y.xl p)) :=
  (((bfunOp_commute i j p Y).symm).add_left (prodMap_xl_commute i p Y)).sub_left
    (prodMap_xl_commute j p Y)

/-- The negative of a linear map that commutes with `g` commutes with `g`. -/
theorem commute_neg_left_linearMap {V : Type*} [AddCommGroup V] [Module k V] {f g : V →ₗ[k] V}
    (h : Commute f g) : Commute (-f) g := by
  have e : f ∘ₗ g = g ∘ₗ f := h.eq
  change (-f) ∘ₗ g = g ∘ₗ (-f)
  rw [LinearMap.neg_comp, LinearMap.comp_neg, e]

/-- An operator on `Y × Y` that commutes with `bfunOp` and with the componentwise
multiplications by the variables commutes with the left action on the model of the tensor
product with a Soergel bimodule. -/
theorem Bfun.xl_of_commute (Y : BimoduleComplex k n)
    (f : Y.carrier × Y.carrier →ₗ[k] Y.carrier × Y.carrier)
    (h1 : Commute f (bfunOp i j Y)) (h2 : ∀ p, Commute f ((Y.xl p).prodMap (Y.xl p)))
    (p : Fin n) (u : Y.carrier × Y.carrier) :
    f (((Y.xl p).prodMap (Y.xl p) + eps k i j p • bfunOp i j Y) u) =
      ((Y.xl p).prodMap (Y.xl p) + eps k i j p • bfunOp i j Y) (f u) := by
  have e1 : f (bfunOp i j Y u) = bfunOp i j Y (f u) := LinearMap.congr_fun h1.eq u
  have e2 : f ((Y.xl p).prodMap (Y.xl p) u) = (Y.xl p).prodMap (Y.xl p) (f u) :=
    LinearMap.congr_fun (h2 p).eq u
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_add, map_smul, e1, e2]

/-- An operator on `Y × Y` that commutes with the componentwise differential anticommutes with
the differentials of the models, when regarded as a map of homological degree one. -/
theorem Bfun.anti_of_commute (Y : BimoduleComplex k n)
    (f : Y.carrier × Y.carrier →ₗ[k] Y.carrier × Y.carrier)
    (h : ∀ u, f (Y.d.prodMap Y.d u) = Y.d.prodMap Y.d (f u)) (u : Y.carrier × Y.carrier) :
    f (((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d).prodMap ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d) u) +
      Y.d.prodMap Y.d (f u) = 0 := by
  have e : (((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d).prodMap
      ((((-1 : ℤ).negOnePow : ℤ) : k) • Y.d)) u = -(Y.d.prodMap Y.d u) := by
    refine Prod.ext ?_ ?_ <;> simp
  rw [e, map_neg, h]
  exact neg_add_cancel _

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_i` commutes with the componentwise differential. -/
theorem bfunOp_d (Y : BimoduleComplex k n) (u : Y.carrier × Y.carrier) :
    bfunOp i j Y (Y.d.prodMap Y.d u) = Y.d.prodMap Y.d (bfunOp i j Y u) := by
  refine Prod.ext ?_ ?_ <;> simp [bfunOp, Y.d_xl_apply]

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_j` commutes with the componentwise differential. -/
theorem upsOp_d (Y : BimoduleComplex k n) (u : Y.carrier × Y.carrier) :
    upsOp i j Y (Y.d.prodMap Y.d u) = Y.d.prodMap Y.d (upsOp i j Y u) := by
  refine Prod.ext ?_ ?_ <;> simp [upsOp, bfunOp, Y.d_xl_apply]

/-- The map `-(x_i ⊗ 1 - 1 ⊗ x_i)` between consecutive terms of the minimal complex of a
power of a crossing. -/
def thetaMap (Y : BimoduleComplex k n) : TwistMap (Bfun i j (Y.shift 2 (-1))) (Bfun i j Y) where
  toFun := -bfunOp i j Y
  isBimodHom := (bfunOp_isRHom i j Y).neg.isBimodHom (fun p u =>
    Bfun.xl_of_commute i j Y (-bfunOp i j Y) (commute_neg_left_linearMap (Commute.refl _))
      (fun p => commute_neg_left_linearMap (bfunOp_commute i j p Y).symm) p u)
  anti u := Bfun.anti_of_commute Y (-bfunOp i j Y) (fun u => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, bfunOp_d, map_neg]) u

/-- The map `-(x_i ⊗ 1 - 1 ⊗ x_j)` between consecutive terms of the minimal complex of a
power of a crossing. -/
def upsMap (Y : BimoduleComplex k n) : TwistMap (Bfun i j (Y.shift 2 (-1))) (Bfun i j Y) where
  toFun := -upsOp i j Y
  isBimodHom := (upsOp_isRHom i j Y).neg.isBimodHom (fun p u =>
    Bfun.xl_of_commute i j Y (-upsOp i j Y)
      (commute_neg_left_linearMap (upsOp_commute_bfunOp i j Y))
      (fun p => commute_neg_left_linearMap (upsOp_commute_prodMap i j Y p)) p u)
  anti u := Bfun.anti_of_commute Y (-upsOp i j Y) (fun u => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, upsOp_d, map_neg]) u

/-- The map between consecutive terms of the minimal complex of a power of a crossing:
`-(x_i ⊗ 1 - 1 ⊗ x_i)` or `-(x_i ⊗ 1 - 1 ⊗ x_j)`, according to the parity. -/
def epsMap (Y : BimoduleComplex k n) (par : Bool) :
    TwistMap (Bfun i j (Y.shift 2 (-1))) (Bfun i j Y) :=
  if par then thetaMap i j Y else upsMap i j Y

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_i` kills the image of `x_i ⊗ 1 - 1 ⊗ x_j`. -/
theorem bfunOp_upsOp (Y : BimoduleComplex k n) (u : Y.carrier × Y.carrier) :
    bfunOp i j Y (upsOp i j Y u) = 0 := by
  refine Prod.ext ?_ ?_ <;> simp [upsOp, bfunOp, xl_eq_smul] <;> module

/-- The operator `x_i ⊗ 1 - 1 ⊗ x_j` kills the image of `x_i ⊗ 1 - 1 ⊗ x_i`. -/
theorem upsOp_bfunOp (Y : BimoduleComplex k n) (u : Y.carrier × Y.carrier) :
    upsOp i j Y (bfunOp i j Y u) = 0 := by
  refine Prod.ext ?_ ?_ <;> simp [upsOp, bfunOp, xl_eq_smul] <;> module

/-- The negatives of `x_i ⊗ 1 - 1 ⊗ x_i` and `x_i ⊗ 1 - 1 ⊗ x_j` compose to zero. -/
theorem neg_bfunOp_neg_upsOp (Y : BimoduleComplex k n) (u : Y.carrier × Y.carrier) :
    (-bfunOp i j Y) ((-upsOp i j Y) u) = 0 := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg, bfunOp_upsOp]

/-- The negatives of `x_i ⊗ 1 - 1 ⊗ x_j` and `x_i ⊗ 1 - 1 ⊗ x_i` compose to zero. -/
theorem neg_upsOp_neg_bfunOp (Y : BimoduleComplex k n) (u : Y.carrier × Y.carrier) :
    (-upsOp i j Y) ((-bfunOp i j Y) u) = 0 := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg, upsOp_bfunOp]

/-- The multiplication `B ⊗ X → X` kills the image of `x_i ⊗ 1 - 1 ⊗ x_i`. -/
theorem fhMap_bfunOp (X : BimoduleComplex k n) (u : X.carrier × X.carrier) :
    (fhMap i j X).toFun (bfunOp i j X u) = 0 := by
  change (-X.xl i u.1 - X.xl i (X.xl j u.2)) + X.xl i (u.1 + X.xl j u.2) = 0
  simp only [xl_eq_smul]
  module

/-- The multiplication `B ⊗ X → X` kills the image of `-(x_i ⊗ 1 - 1 ⊗ x_i)`. -/
theorem fhMap_neg_bfunOp (X : BimoduleComplex k n) (u : X.carrier × X.carrier) :
    (fhMap i j X).toFun ((-bfunOp i j X) u) = 0 := by
  have h := fhMap_bfunOp i j X u
  rw [LinearMap.neg_apply]
  exact (map_neg (fhMap i j X).toFun (bfunOp i j X u)).trans (neg_eq_zero.mpr h)

/-- One stage of the minimal complex of a power of a crossing: the complex `D` built so far,
the coefficient complex `Y` of the Soergel bimodule attached last, the map `g` from that
bimodule to `D`, and the parity which decides the next map. -/
structure Tower (k : Type) [CommRing k] {n : ℕ} (i j : Fin n) where
  /-- The coefficient complex of the bimodule attached last. -/
  Y : BimoduleComplex k n
  /-- The complex built before. -/
  D : BimoduleComplex k n
  /-- The map from the bimodule attached last to the complex built before. -/
  g : TwistMap (Bfun i j Y) D
  /-- The parity: `true` when the next map is `-(x_i ⊗ 1 - 1 ⊗ x_i)`. -/
  par : Bool
  vanish : ∀ u, g.toFun ((epsMap i j Y par).toFun u) = 0

variable {i j}

/-- The complex of a stage: the twisted direct sum of the bimodule attached last and the
complex built before. -/
def Tower.total (T : Tower k i j) : BimoduleComplex k n := twist (Bfun i j T.Y) T.D T.g

/-- The map from the next bimodule to the complex of a stage. -/
def Tower.nextMap (T : Tower k i j) : TwistMap (Bfun i j (T.Y.shift 2 (-1))) T.total where
  toFun := twist.inl ∘ₗ (epsMap i j T.Y T.par).toFun
  isBimodHom := (twist.inl_isBimodHom.comp (epsMap i j T.Y T.par).isBimodHom).congr_deg
    (by norm_num) (by norm_num)
  anti u := twist.ext ((epsMap i j T.Y T.par).anti u) (by
    change (0 : T.D.carrier) + (T.g.toFun ((epsMap i j T.Y T.par).toFun u) + T.D.d 0) = 0
    rw [T.vanish, map_zero, add_zero, add_zero])

/-- Two consecutive maps of the minimal complex compose to zero. -/
theorem epsMap_epsMap (Y : BimoduleComplex k n) (par : Bool)
    (u : (Bfun i j ((Y.shift 2 (-1)).shift 2 (-1))).carrier) :
    (epsMap i j Y par).toFun ((epsMap i j (Y.shift 2 (-1)) (!par)).toFun u) = 0 := by
  cases par
  · exact neg_upsOp_neg_bfunOp i j Y u
  · exact neg_bfunOp_neg_upsOp i j Y u

/-- The next stage of the minimal complex. -/
def Tower.next (T : Tower k i j) : Tower k i j where
  Y := T.Y.shift 2 (-1)
  D := T.total
  g := T.nextMap
  par := !T.par
  vanish u := by
    change twist.inl ((epsMap i j T.Y T.par).toFun
      ((epsMap i j (T.Y.shift 2 (-1)) (!T.par)).toFun u)) = 0
    rw [epsMap_epsMap, map_zero]

variable (i j)

/-- The first stage of the minimal complex: the model of the tensor product of the complex of
one crossing with `X`. -/
def Tower.base (X : BimoduleComplex k n) : Tower k i j where
  Y := X.shift 1 (-1)
  D := X
  g := fhMap i j X
  par := true
  vanish u := fhMap_neg_bfunOp i j X u

/-- The explicit model of `F(σ) ⊗ X`, where `F(σ) = (B(-1) → R)` is the complex of the positive
crossing for the transposition of `i` and `j` in the normalisation of Hogancamp and Mellit. -/
abbrev Fh (X : BimoduleComplex k n) : BimoduleComplex k n :=
  twist (Bfun i j (X.shift 1 (-1))) X (fhMap i j X)

/-- The stages of the minimal complex of the powers of a crossing tensored with `X`: the stage
`m` is a complex `B → B → ⋯ → B → X` with `m + 1` copies of the Soergel bimodule. -/
def minimalTower (X : BimoduleComplex k n) : ℕ → Tower k i j
  | 0 => Tower.base i j X
  | m + 1 => (minimalTower X m).next

end Tower

end BimoduleComplex

end Soergel

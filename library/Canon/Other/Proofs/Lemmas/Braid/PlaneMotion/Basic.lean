import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Motions of the plane

A motion of the plane is a smooth path of diffeomorphisms, the identity up to time `0` and
constant from time `1` on. Motions are composed by running one after the other and reversed by
running backwards. With time read as height, a motion is a diffeomorphism of space that keeps the
heights; it is the end of an ambient isotopy, also after any change of the time.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

/-- A smooth path of diffeomorphisms of the plane, the identity up to time `0` and constant from
time `1` on. -/
structure PlaneMotion where
  /-- The diffeomorphism at a time. -/
  toFun : ℝ → ℂ → ℂ
  /-- Its inverse. -/
  invFun : ℝ → ℂ → ℂ
  contDiff_toFun : ContDiff ℝ ∞ (Function.uncurry toFun)
  contDiff_invFun : ContDiff ℝ ∞ (Function.uncurry invFun)
  left_inv : ∀ z v, invFun z (toFun z v) = v
  right_inv : ∀ z v, toFun z (invFun z v) = v
  before : ∀ z ≤ 0, ∀ v, toFun z v = v
  after : ∀ z, 1 ≤ z → ∀ v, toFun z v = toFun 1 v

namespace PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The point over `w` at height `z`. -/
def point (w : ℂ) (z : ℝ) : V := !₂[w.re, w.im, z]

/-- The projection of space onto the plane. -/
def shadow (y : V) : ℂ := ⟨y 0, y 1⟩

@[simp] lemma point_two (w : ℂ) (z : ℝ) : point w z 2 = z := by simp [point]

@[simp] lemma shadow_point (w : ℂ) (z : ℝ) : shadow (point w z) = w := by
  simp [point, shadow]

@[simp] lemma point_shadow (y : V) : point (shadow y) (y 2) = y := by
  ext i
  fin_cases i <;> simp [point, shadow]

lemma point_inj {w w' : ℂ} {z z' : ℝ} : point w z = point w' z' ↔ w = w' ∧ z = z' :=
  ⟨fun h => ⟨by simpa using congrArg shadow h, by simpa using congrArg (fun y : V => y 2) h⟩,
    fun h => by rw [h.1, h.2]⟩

lemma contDiff_point : ContDiff ℝ ∞ fun x : ℂ × ℝ => point x.1 x.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [point]
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact contDiff_snd

lemma contDiff_shadow : ContDiff ℝ ∞ shadow := by
  have h : shadow = fun y : V => Complex.equivRealProdCLM.symm (y 0, y 1) := by
    funext y
    apply Complex.ext <;> simp [shadow, Complex.equivRealProdCLM_symm_apply]
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)

variable (F G : PlaneMotion)

/-- The motion depends smoothly on the time and the point. -/
lemma contDiff_toFun_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    (hn : n ≤ ∞) {f : X → ℝ} {g : X → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => F.toFun (f x) (g x) :=
  (F.contDiff_toFun.of_le hn).comp (hf.prodMk hg)

/-- The inverse depends smoothly on the time and the point. -/
lemma contDiff_invFun_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    (hn : n ≤ ∞) {f : X → ℝ} {g : X → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => F.invFun (f x) (g x) :=
  (F.contDiff_invFun.of_le hn).comp (hf.prodMk hg)

/-- A motion is the identity at time `0`. -/
@[simp] lemma toFun_zero (v : ℂ) : F.toFun 0 v = v := F.before 0 le_rfl v

lemma injective (z : ℝ) : Function.Injective (F.toFun z) :=
  Function.LeftInverse.injective (F.left_inv z)

lemma invFun_before {z : ℝ} (hz : z ≤ 0) (v : ℂ) : F.invFun z v = v :=
  F.injective z (by rw [F.right_inv, F.before z hz])

/-- The motion that does nothing. -/
protected def refl : PlaneMotion where
  toFun _ v := v
  invFun _ v := v
  contDiff_toFun := contDiff_snd
  contDiff_invFun := contDiff_snd
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  before _ _ _ := rfl
  after _ _ _ := rfl

@[simp] lemma refl_toFun (z : ℝ) (v : ℂ) : PlaneMotion.refl.toFun z v = v := rfl

/-- The motion `F` followed by the motion `G`, each in half of the time. -/
def trans : PlaneMotion where
  toFun z v := G.toFun (2 * z - 1) (F.toFun (2 * z) v)
  invFun z v := F.invFun (2 * z) (G.invFun (2 * z - 1) v)
  contDiff_toFun := G.contDiff_toFun_comp le_rfl
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    (F.contDiff_toFun_comp le_rfl (contDiff_const.mul contDiff_fst) contDiff_snd)
  contDiff_invFun := F.contDiff_invFun_comp le_rfl (contDiff_const.mul contDiff_fst)
    (G.contDiff_invFun_comp le_rfl ((contDiff_const.mul contDiff_fst).sub contDiff_const)
      contDiff_snd)
  left_inv z v := by rw [G.left_inv, F.left_inv]
  right_inv z v := by rw [F.right_inv, G.right_inv]
  before z hz v := by rw [G.before _ (by linarith), F.before _ (by linarith)]
  after z hz v := by
    rw [G.after _ (by linarith : (1 : ℝ) ≤ 2 * z - 1), F.after _ (by linarith : (1 : ℝ) ≤ 2 * z),
      G.after (2 * 1 - 1) (by norm_num), F.after (2 * 1) (by norm_num)]

lemma trans_toFun (z : ℝ) (v : ℂ) :
    (F.trans G).toFun z v = G.toFun (2 * z - 1) (F.toFun (2 * z) v) := rfl

lemma trans_toFun_of_le {z : ℝ} (hz : z ≤ 1 / 2) (v : ℂ) :
    (F.trans G).toFun z v = F.toFun (2 * z) v := G.before _ (by linarith) _

lemma trans_toFun_of_ge {z : ℝ} (hz : 1 / 2 ≤ z) (v : ℂ) :
    (F.trans G).toFun z v = G.toFun (2 * z - 1) (F.toFun 1 v) := by
  rw [trans_toFun, F.after _ (by linarith)]

lemma trans_toFun_one (v : ℂ) : (F.trans G).toFun 1 v = G.toFun 1 (F.toFun 1 v) := by
  rw [F.trans_toFun_of_ge G (by norm_num)]
  norm_num

/-- The motion `F` run backwards. -/
def symm : PlaneMotion where
  toFun z v := F.toFun (1 - z) (F.invFun 1 v)
  invFun z v := F.toFun 1 (F.invFun (1 - z) v)
  contDiff_toFun := F.contDiff_toFun_comp le_rfl (contDiff_const.sub contDiff_fst)
    (F.contDiff_invFun_comp le_rfl contDiff_const contDiff_snd)
  contDiff_invFun := F.contDiff_toFun_comp le_rfl contDiff_const
    (F.contDiff_invFun_comp le_rfl (contDiff_const.sub contDiff_fst) contDiff_snd)
  left_inv z v := by rw [F.left_inv, F.right_inv]
  right_inv z v := by rw [F.left_inv, F.right_inv]
  before z hz v := by rw [F.after _ (by linarith), F.right_inv]
  after z hz v := by rw [F.before _ (by linarith), F.before _ (by norm_num)]

lemma symm_toFun (z : ℝ) (v : ℂ) : F.symm.toFun z v = F.toFun (1 - z) (F.invFun 1 v) := rfl

@[simp] lemma symm_toFun_one (v : ℂ) : F.symm.toFun 1 v = F.invFun 1 v := by
  rw [symm_toFun, sub_self, toFun_zero]

/-- The commutator of two motions: `G` backwards, then `F` backwards, then `G`, then `F`. Read
upwards this is the braid word of `F`, then that of `G`, then their inverses. -/
def commutator : PlaneMotion := ((G.symm.trans F.symm).trans G).trans F

/-- The motion moves nothing outside the set. -/
def SupportedIn (C : Set ℂ) : Prop := ∀ z, ∀ v ∉ C, F.toFun z v = v

namespace SupportedIn

variable {F G} {C D : Set ℂ}

lemma mono (h : F.SupportedIn C) (hCD : C ⊆ D) : F.SupportedIn D :=
  fun z v hv => h z v fun h' => hv (hCD h')

lemma mem (h : F.SupportedIn C) (z : ℝ) {v : ℂ} (hv : v ∈ C) : F.toFun z v ∈ C := by
  by_contra hn
  have hfix := F.injective z (h z _ hn)
  exact hn (hfix.symm ▸ hv)

lemma invFun_eq (h : F.SupportedIn C) (z : ℝ) {v : ℂ} (hv : v ∉ C) : F.invFun z v = v :=
  F.injective z (by rw [F.right_inv, h z v hv])

lemma trans (hF : F.SupportedIn C) (hG : G.SupportedIn C) : (F.trans G).SupportedIn C :=
  fun z v hv => by rw [trans_toFun, hF _ v hv, hG _ v hv]

lemma symm (h : F.SupportedIn C) : F.symm.SupportedIn C :=
  fun z v hv => by rw [symm_toFun, h.invFun_eq 1 hv, h _ v hv]

lemma commutator (hF : F.SupportedIn C) (hG : G.SupportedIn C) :
    (F.commutator G).SupportedIn C :=
  ((hG.symm.trans hF.symm).trans hG).trans hF

end SupportedIn

lemma commutator_toFun_one (v : ℂ) : (F.commutator G).toFun 1 v =
    F.toFun 1 (G.toFun 1 (F.invFun 1 (G.invFun 1 v))) := by
  simp [commutator, trans_toFun_one]

/-- The ambient isotopy that applies at height `z` the motion at the time `t * φ z`. -/
def isotopy {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : AmbientIsotopy where
  toFun t y := point (F.toFun (t * φ (y 2)) (shadow y)) (y 2)
  invFun t y := point (F.invFun (t * φ (y 2)) (shadow y)) (y 2)
  smooth := contDiff_point.comp (((F.contDiff_toFun.comp
    ((contDiff_fst.mul (hφ.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      contDiff_snd))).prodMk (contDiff_shadow.comp contDiff_snd)))).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd))
  smooth_inv := contDiff_point.comp (((F.contDiff_invFun.comp
    ((contDiff_fst.mul (hφ.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      contDiff_snd))).prodMk (contDiff_shadow.comp contDiff_snd)))).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd))
  left_inv t y := by simp [F.left_inv]
  right_inv t y := by simp [F.right_inv]
  map_zero y := by simp

/-- The isotopy ends at the map that applies at height `z` the motion at time `φ z`. -/
lemma isotopy_toFun_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : V) :
    (F.isotopy hφ).toFun 1 y = point (F.toFun (φ (y 2)) (shadow y)) (y 2) := by
  simp [isotopy]

end PlaneMotion

end Canon

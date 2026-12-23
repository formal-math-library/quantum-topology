import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative
import Canon.Lemmas.LanglandsTheory.Tori.ModificationClass

/-!
# Two line bundles with one restriction off a divisor

Let the ideal `I` of `i : Z ⟶ Y` be a line bundle and let `j : U ⟶ Y` be the complement of `Z`.
Let `L` and `M` be line bundles on `Y` with one restriction `N` to `U`, given by maps to the direct
image of `N`. A generator of `L` is then a generator of `M` times a function on `U`, which has a
pole of finite order along `Z`.

## Main results

* `SatakeTheory.Tori.exists_pow_mul_eq_app`: functions off the divisor have poles of finite order.
* `SatakeTheory.Tori.relatedAlike_tmul_powSection`: if generators of `L` times the `n`-th power of
  a local equation are generators of `M`, then `L ⊗ I ^ n` and `M` are glued alike.
* `SatakeTheory.Tori.exists_common_generator`: common generators off the divisor.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry LanglandsTheory
open AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Z Y U Y' : Scheme.{u}} {i : Z ⟶ Y} {j : U ⟶ Y}

/-- Modules with generators related alike near the image of a morphism have isomorphic inverse
images. -/
theorem nonempty_pullback_iso_of_relatedAlike {K M : Y.Modules} (hK : K.IsQuasicoherent)
    (hM : M.IsQuasicoherent) {ι : Type*} {V : ι → Y.Opens} {e : ∀ p, Γ(K, V p)}
    {e' : ∀ p, Γ(M, V p)} (he : ∀ p, IsGenerator K (e p)) (he' : ∀ p, IsGenerator M (e' p))
    (h : RelatedAlike e e') (w : Y' ⟶ Y) (hw : ∀ y, ∃ p, w y ∈ V p) :
    Nonempty ((Scheme.Modules.pullback w).obj K ≅ (Scheme.Modules.pullback w).obj M) := by
  refine ⟨(existsUnique_iso_of_generators (V := fun p => w ⁻¹ᵁ V p)
    (top_le_iff.1 fun y _ => Opens.mem_iSup.2 (hw y)) (fun p => (he p).pullbackSection w hK)
    (fun p => (he' p).pullbackSection w hM) fun p p' y hy => ?_).choose⟩
  obtain ⟨W, hW, c, hyW, hc, hc'⟩ := h p p' (w y) hy
  have key : ∀ {F : Y.Modules} {s : Γ(F, V p)} {t : Γ(F, V p')},
      F.res (hW.trans inf_le_left) s = c • F.res (hW.trans inf_le_right) t →
      ((Scheme.Modules.pullback w).obj F).res (w.preimage_mono (hW.trans inf_le_left))
          (pullbackSectionHom w F le_rfl s) =
        w.app W c • ((Scheme.Modules.pullback w).obj F).res
          (w.preimage_mono (hW.trans inf_le_right)) (pullbackSectionHom w F le_rfl t) :=
    fun {F s t} h => by
      have := congrArg (pullbackSectionHom w F (le_refl (w ⁻¹ᵁ W))) h
      rw [pullbackSection_smul, pullbackSection_res, pullbackSection_res] at this
      rwa [res_pullbackSection, res_pullbackSection, Scheme.Hom.app_eq_appLE]
  exact ⟨w ⁻¹ᵁ W, w.preimage_mono hW, w.app W c, hyW, key hc, key hc'⟩

variable [IsOpenImmersion j] (hj : Set.range j.base = (Set.range i.base)ᶜ)
  {V : Y.Opens} {q : Γ(idealModule i, V)} (hq : IsGenerator (idealModule i) q)

include hj hq

/-- A local equation is invertible exactly off the divisor. -/
theorem basicOpen_idealFun : Y.basicOpen (idealFun i q) = V ⊓ j.opensRange := by
  refine le_antisymm (le_inf (Y.basicOpen_le _) fun z hz => ?_) ?_
  · refine (hj.ge ?_ : z ∈ Set.range j.base)
    rintro ⟨t, rfl⟩
    exact ((disjoint_basicOpen_idealFun q).le (show t ∈ _ from hz) : t ∈ (⊥ : Z.Opens))
  · have hbot : i ⁻¹ᵁ (V ⊓ j.opensRange) = ⊥ :=
      eq_bot_iff.2 fun t ht => (hj.le ht.2 ⟨t, rfl⟩).elim
    have h := Y.basicOpen_of_isUnit (isUnit_idealFun_of_preimage_eq_bot hq inf_le_left hbot)
    rw [Scheme.basicOpen_res] at h
    exact h.ge.trans inf_le_right

/-- A local equation is invertible off the divisor. -/
theorem isUnit_app_idealFun : IsUnit (j.app V (idealFun i q)) := by
  have h : U.basicOpen (j.app V (idealFun i q)) = j ⁻¹ᵁ V := by
    rw [← Scheme.preimage_basicOpen, basicOpen_idealFun hj hq]
    exact le_antisymm (j.preimage_mono inf_le_left) fun u hu => ⟨hu, u, rfl⟩
  exact U.toRingedSpace.isUnit_of_isUnit_germ _ _ fun x hx =>
    (U.mem_basicOpen (j.app V (idealFun i q)) x hx).1 (h.ge hx)

/-- **Functions off the divisor have poles of finite order.** -/
theorem exists_pow_mul_eq_app (hV : IsAffineOpen V) (r : Γ(U, j ⁻¹ᵁ V)) :
    ∃ (n : ℕ) (a : Γ(Y, V)), j.app V a = j.app V (idealFun i q) ^ n * r := by
  let D := Y.basicOpen (idealFun i q)
  have hD : D = V ⊓ j.opensRange := basicOpen_idealFun hj hq
  have hDV : D ≤ V := Y.basicOpen_le _
  have hVD : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ D := fun u hu => hD.ge ⟨hu, u, rfl⟩
  have : IsIso (j.app D) := j.isIso_app D (hD.le.trans inf_le_right)
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (j.app D)).2
    (U.presheaf.map (homOfLE (j.preimage_mono hDV)).op r)
  obtain ⟨n, a, ha⟩ := exists_eq_pow_mul_of_isAffineOpen Y V hV (idealFun i q) s
  refine ⟨n, a, ?_⟩
  have key : ∀ b : Γ(Y, V), j.app V b = j.appLE D (j ⁻¹ᵁ V) hVD
      (Y.presheaf.map (homOfLE hDV).op b) := fun b => by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE]
  have hs' : j.appLE D (j ⁻¹ᵁ V) hVD s = r := by
    have h := congrArg (U.presheaf.map (homOfLE hVD).op) hs
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map] at h
    exact h.trans (ConcreteCategory.congr_hom (U.presheaf.map_id _) r)
  have h := congrArg (j.appLE D (j ⁻¹ᵁ V) hVD) ha
  rw [map_mul, map_pow, hs'] at h
  rw [key, key]
  exact h

variable {L M : Y.Modules} {N : U.Modules} {φ : L ⟶ (Scheme.Modules.pushforward j).obj N}
  {ψ : M ⟶ (Scheme.Modules.pushforward j).obj N}

/-- A generator of one bundle is one of the other times a function with a pole. -/
theorem exists_pow_smul_eq_smul (hV : IsAffineOpen V) (l : Γ(L, V)) {m : Γ(M, V)}
    (hm : IsGenerator N (pushApp j ψ V m)) : ∃ (n : ℕ) (a : Γ(Y, V)),
      pushApp j φ V (idealFun i q ^ n • l) = pushApp j ψ V (a • m) := by
  obtain ⟨r, hr⟩ := (hm _ le_rfl).2 (pushApp j φ V l)
  obtain ⟨n, a, ha⟩ := exists_pow_mul_eq_app hj hq hV r
  refine ⟨n, a, ?_⟩
  rw [app_smul_pushforward, app_smul_pushforward, ha, ← hr, map_pow, mul_smul]
  dsimp only
  rw [res_self]

/-- A common zero along the divisor can be cancelled. -/
theorem pow_smul_eq_smul_of_succ {l : Γ(L, V)} {m : Γ(M, V)} {n : ℕ} {a : Γ(Y, V)}
    (h : pushApp j φ V (idealFun i q ^ (n + 1) • l) =
      pushApp j ψ V ((a * idealFun i q) • m)) :
    pushApp j φ V (idealFun i q ^ n • l) = pushApp j ψ V (a • m) := by
  obtain ⟨v, hv⟩ := isUnit_app_idealFun hj hq
  rw [pow_succ', mul_comm a, mul_smul, mul_smul, app_smul_pushforward,
    app_smul_pushforward (r := idealFun i q), ← hv] at h
  have := congrArg (fun s : Γ(N, j ⁻¹ᵁ V) => (↑v⁻¹ : Γ(U, j ⁻¹ᵁ V)) • s) h
  simpa only [smul_smul, Units.inv_mul, one_smul] using this

omit hq

variable (hI : (idealModule i).IsInvertible)
  (hψ : ∀ {W : Y.Opens} {m : Γ(M, W)}, IsGenerator M m → IsGenerator N (pushApp j ψ W m))

include hI hψ

/-- **Twists of generators of `L` are related as the generators of `M` to which they go.** -/
theorem relatedAlike_tmul_powSection (n : ℕ) {ι : Type*} {V : ι → Y.Opens} {l : ∀ p, Γ(L, V p)}
    {m : ∀ p, Γ(M, V p)} {q : ∀ p, Γ(idealModule i, V p)} (hl : ∀ p, IsGenerator L (l p))
    (hm : ∀ p, IsGenerator M (m p)) (hq : ∀ p, IsGenerator (idealModule i) (q p))
    (h : ∀ p, pushApp j φ (V p) (idealFun i (q p) ^ n • l p) = pushApp j ψ (V p) (m p)) :
    RelatedAlike (fun p => tmul (l p) (powSection (q p) n)) m := by
  intro p p' y hy
  let W := V p ⊓ V p'
  obtain ⟨α, hα⟩ := (hl p' W inf_le_right).2 (L.res inf_le_left (l p))
  obtain ⟨β, hβ⟩ := (hm p' W inf_le_right).2 (M.res inf_le_left (m p))
  obtain ⟨c, hc⟩ := (hq p' W inf_le_right).2 ((idealModule i).res inf_le_left (q p))
  dsimp only at hα hβ hc
  have hβα : β = α * c ^ n := by
    refine injective_app_of_range_eq_compl hI hj W
      ((hψ ((hm p').res (inf_le_right : W ≤ V p')) _ le_rfl).1 ?_)
    dsimp only
    rw [res_self, ← app_smul_pushforward, ← app_smul_pushforward, hβ, ← res_app_pushforward, ← h,
      res_app_pushforward j φ (inf_le_left : W ≤ V p), mul_smul, app_smul_pushforward,
      app_smul_pushforward, ← res_app_pushforward j ψ, ← h p',
      res_app_pushforward j φ (inf_le_right : W ≤ V p'), ← app_smul_pushforward,
      ← app_smul_pushforward, res_smul, res_smul, ← hα, map_pow, map_pow,
      ← idealFun_res (inf_le_left : W ≤ V p), ← hc,
      idealFun_smul_res (inf_le_right : W ≤ V p'), smul_smul, smul_smul, smul_smul]
    congr 2
    ring
  refine ⟨W, le_rfl, β, hy, ?_, hβ.symm⟩
  dsimp only
  rw [hβα, res_tmul_powSection, res_tmul_powSection, ← hα, ← hc, powSection_smul, smul_tmul_left,
    tmul_smul_right, smul_smul]

/-- Sections that are multiples of one another are multiples by units. -/
theorem isGenerator_smul_of_smul_eq {l : Γ(L, V)} {m : Γ(M, V)} (hm : IsGenerator M m)
    {a a' : Γ(Y, V)} (h : pushApp j φ V l = pushApp j ψ V (a • m))
    (h' : pushApp j ψ V m = pushApp j φ V (a' • l)) : IsGenerator M (a • m) := by
  refine hm.smul (IsUnit.of_mul_eq_one a' (injective_app_of_range_eq_compl hI hj V
    ((hψ hm _ le_rfl).1 ?_)))
  dsimp only
  rw [res_self, map_one, one_smul, mul_comm, map_mul, mul_smul, ← app_smul_pushforward, ← h,
    ← app_smul_pushforward, h']

/-- Multiples of common generators are related alike. -/
theorem smul_eq_of_smul_eq {l l' : Γ(L, V)} {m m' : Γ(M, V)} (hl : IsGenerator L l)
    (hm : IsGenerator M m) (h : pushApp j φ V l = pushApp j ψ V m)
    (h' : pushApp j φ V l' = pushApp j ψ V m') {r : Γ(Y, V)} (hr : m' = r • m) : l' = r • l := by
  obtain ⟨a, ha⟩ := (hl V le_rfl).2 l'
  dsimp only at ha
  rw [res_self] at ha
  have har : a = r := by
    refine injective_app_of_range_eq_compl hI hj V ((hψ hm _ le_rfl).1 ?_)
    dsimp only
    rw [res_self, ← app_smul_pushforward j ψ r, ← hr, ← h', ← ha, app_smul_pushforward, h]
  rw [← ha, har]

/-- **Off the divisor the bundles have common generators.** -/
theorem exists_common_generator (hL : L.IsInvertible) (hM : M.IsInvertible)
    (hφ : ∀ {W : Y.Opens} {l : Γ(L, W)}, IsGenerator L l → IsGenerator N (pushApp j φ W l))
    (n : ℕ) {y : Y} (hy : y ∉ Set.range i.base) :
    ∃ (V : Y.Opens) (l : Γ(L, V)) (m : Γ(M, V)) (q : Γ(idealModule i, V)), y ∈ V ∧
      IsGenerator L l ∧ IsGenerator M m ∧ IsGenerator (idealModule i) q ∧
        pushApp j φ V (idealFun i q ^ n • l) = pushApp j ψ V m := by
  obtain ⟨V₁, h₁, l, hl⟩ := hL.exists_isGenerator y
  obtain ⟨V₂, h₂, m, hm⟩ := hM.exists_isGenerator y
  obtain ⟨V₃, h₃, q, hq⟩ := hI.exists_isGenerator y
  let V := V₁ ⊓ V₂ ⊓ V₃ ⊓ j.opensRange
  have l₁ : V ≤ V₁ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have l₂ : V ≤ V₂ := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have l₃ : V ≤ V₃ := inf_le_left.trans inf_le_right
  let f := idealFun i ((idealModule i).res l₃ q)
  have hu : IsUnit f := by
    have hbot : i ⁻¹ᵁ V = ⊥ := eq_bot_iff.2 fun t ht => (hj.le ht.2 ⟨t, rfl⟩).elim
    have := isUnit_idealFun_of_preimage_eq_bot hq l₃ hbot
    rwa [← idealFun_res l₃ q] at this
  have : IsIso (j.app V) := j.isIso_app V inf_le_right
  have hs := (ConcreteCategory.bijective_of_isIso (j.app V)).2
  obtain ⟨r, hr⟩ := (hψ (hm.res l₂) _ le_rfl).2 (pushApp j φ V (f ^ n • L.res l₁ l))
  obtain ⟨r', hr'⟩ := (hφ ((hl.res l₁).smul (hu.pow n)) _ le_rfl).2 (pushApp j ψ V (M.res l₂ m))
  obtain ⟨a, rfl⟩ := hs r
  obtain ⟨a', rfl⟩ := hs r'
  dsimp only at hr hr'
  rw [res_self, ← app_smul_pushforward] at hr hr'
  exact ⟨V, _, a • M.res l₂ m, _, ⟨⟨⟨h₁, h₂⟩, h₃⟩, hj.ge hy⟩, hl.res l₁,
    isGenerator_smul_of_smul_eq hj hI hψ (hm.res l₂) hr.symm hr'.symm, hq.res l₃, hr.symm⟩

end SatakeTheory.Tori

end

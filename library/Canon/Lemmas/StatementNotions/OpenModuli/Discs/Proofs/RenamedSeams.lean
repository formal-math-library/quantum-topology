/-
Automorphisms of glued surfaces that rename the seams.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CompositeExists
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Isotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Gluing
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Types

/-!
# Automorphisms that rename the seams

If the pieces of a glued surface do not change when the open boundaries between them are renamed,
then the glued surface has an automorphism that renames the seams.

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.exists_diffeomorphism`: the automorphism, and
  what it does to orientations.
-/

open ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily

variable {L : Type u}

/-- Smooth isomorphisms that respect the pieces carry the glued orientations. -/
theorem SurfaceFamily.IsSmoothIso.carries_of_glues {α α' α'' β β' β'' : OpenClosedBoundary L}
    {n : ℕ} {X X' : SurfaceFamily α β n} {Y Y' : SurfaceFamily α' β' n}
    {Z Z' : SurfaceFamily α'' β'' n} {i j i' j' φ ψ χ} {a b c a' b' c'} (hχ : IsSmoothIso Z Z' χ)
    (h : (orientationTheory L).Glues (X := X) (Y := Y) i j a b c)
    (h' : (orientationTheory L).Glues (X := X') (Y := Y') i' j' a' b' c')
    (ha : (orientationTheory L).Carries φ a a') (hb : (orientationTheory L).Carries ψ b b')
    (hi : ∀ b x, χ b (i b x) = i' b (φ b x)) (hj : ∀ b y, χ b (j b y) = j' b (ψ b y)) :
    (orientationTheory L).Carries χ c c' :=
  Glues.carries h h' ha hb hχ.isPairIso hi hj

/-- Let `f` rename the open boundaries along which `Z` is glued. If `B` and `D` do not change under
this, the two isomorphisms give an automorphism of `Z`. -/
theorem SurfaceFamily.IsComposite.exists_diffeomorphism {α β γ : OpenClosedBoundary L}
    {B : SurfaceFamily α γ 0} {D : SurfaceFamily γ β 0} {Z : SurfaceFamily α β 0} {i j}
    (h : IsComposite B D Z i j) {f : BoundaryIso γ γ} {S : SurfaceFamily γ γ 0} (hS : IsStrip f S)
    {B' : SurfaceFamily α γ 0} {i₁ j₁} (hB : IsComposite B S B' i₁ j₁)
    {D' : SurfaceFamily γ β 0} {i₂ j₂} (hD : IsComposite S D D' i₂ j₂)
    {φ ψ} (hφ : IsSmoothIso B' B φ) (hψ : IsSmoothIso D' D ψ) :
    ∃ g : Z.diffeomorphisms, (∀ b x, g.1 (i b x) = i b (φ b (i₁ b x))) ∧
      (∀ b x, g.1 (j b (ψ b (j₂ b x))) = j b x) ∧
      ∀ {a a' c c' o k l}, (orientationTheory L).Glues i j a c o →
        (orientationTheory L).Glues i₁ j₁ a ((orientationTheory L).one hS) a' →
        (orientationTheory L).Glues i₂ j₂ ((orientationTheory L).one hS) c c' →
        (orientationTheory L).Carries φ a' (if Even k then a else (orientationTheory L).neg a) →
        (orientationTheory L).Carries ψ c' (if Even l then c else (orientationTheory L).neg c) →
        Even ((orientationTheory L).parity (g : Z.MappingClassGroup) + k + l) := by
  obtain ⟨W, p, q, hW⟩ := exists_isComposite B' D
  obtain ⟨m, hm, hp, hq⟩ := hB.assoc hW hD
  obtain ⟨χ, hχ, e₁, e₂⟩ := hW.exists_isSmoothIso h hφ (.refl D)
  obtain ⟨υ, hυ, e₃, e₄⟩ := hm.exists_isSmoothIso h (.refl B) hψ
  let e (b) := Equiv.ofBijective (υ b) ⟨hυ.injective b, hυ.surjective b⟩
  have he : IsSmoothIso Z W fun b => (e b).symm := hυ.symm fun b => (e b).symm_apply_apply
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  let g : Equiv.Perm Z.carrier :=
    (e b₀).symm.trans (Equiv.ofBijective (χ b₀) ⟨hχ.injective b₀, hχ.surjective b₀⟩)
  have hg : (fun _ => ⇑g) = fun b => χ b ∘ (e b).symm := funext fun b => by
    rw [Subsingleton.elim b b₀]
    rfl
  have hg' : ∀ b w, g (υ b w) = χ b w := fun b w =>
    (congrFun (congrFun hg b) _).trans (congrArg (χ b) ((e b).symm_apply_apply w))
  have hγ : IsSmoothIso Z Z fun _ => g := hg ▸ he.trans hχ
  refine ⟨⟨g, hγ⟩, fun b x => ?_, fun b x => ?_, fun {a a' c c' o k l} ho ha hc hk hl => ?_⟩
  · exact ((congrArg g (e₃ b x)).symm.trans (hg' b _)).trans (e₁ b _)
  · exact ((congrArg g (e₄ b _)).symm.trans (hg' b _)).trans
      ((congrArg (χ b) (hq b x)).trans (e₂ b x))
  have hT := isSmooth_orientationTheory L
  generalize hN : (orientationTheory L).neg (X := Z) = N
  obtain ⟨w, hw⟩ := (orientationTheory L).exists_glues hW a' c
  have c₁ : (orientationTheory L).Carries χ w (if Even k then o else N o) :=
    hχ.carries_of_glues hw (by
      split_ifs
      exacts [ho, hN ▸ (orientationTheory L).glues_neg_left ho]) hk
      ((orientationTheory L).carries_refl c) e₁ e₂
  have c₂ : (orientationTheory L).Carries υ w (if Even l then o else N o) :=
    hυ.carries_of_glues ((orientationTheory L).assoc hB hW hD hm hp hq ha hw hc) (by
      split_ifs
      exacts [ho, hN ▸ (orientationTheory L).glues_neg_right ho])
      ((orientationTheory L).carries_refl a) hl e₃ e₄
  have c₃ : (orientationTheory L).Carries (fun _ => ⇑g) (if Even l then o else N o)
      (if Even k then o else N o) :=
    hg ▸ hT.carries_trans he hχ (hT.carries_symm hυ he (fun b => (e b).symm_apply_apply) c₂) c₁
  have hP : Even ((orientationTheory L).parity ((⟨g, hγ⟩ : Z.diffeomorphisms) :
      Z.MappingClassGroup)) ↔ (Even k ↔ Even l) := by
    rw [hT.even_parity_iff ⟨g, hγ⟩ (if Even l then o else N o)]
    refine ⟨fun h₀ => ?_, fun h₀ => by simpa only [h₀] using c₃⟩
    have h₁ := hT.eq_of_carries hγ h₀ c₃
    subst hN
    by_cases hk : Even k <;> by_cases hl : Even l <;> simp only [hk, hl, if_true, if_false] at h₁ ⊢
    exacts [(hT.neg_ne o h₁).elim, (hT.neg_ne o h₁.symm).elim]
  rw [Int.even_add, Int.even_add, hP]
  tauto

end StatementNotions.OpenModuli

end

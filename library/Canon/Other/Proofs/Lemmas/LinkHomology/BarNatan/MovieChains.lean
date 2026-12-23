import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BigonChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KinkChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorTriangleChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MorseChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieMaps
import Canon.Other.Proofs.LinkHomology.BarNatan.Functoriality

/-!
# The formal maps of movies on Khovanov chains

On cycles a formal map of a movie gives, up to one sign and up to chains in the image of the
differential, what a chain map of the movie gives. Hence movies whose formal maps are equal up to
homotopy and sign have chain maps that agree on homology up to sign.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

section Homotopy

variable {f : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R)}
  {g : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D.toUnorientedDiagram → R)}

/-- A map that commutes with the differentials and vanishes after `g ∘ f`, where that is homotopic
to the identity, sends cycles into the image of the differential. -/
theorem apply_mem_range_of_comp_eq_zero
    {F : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hF : khovanovDifferential R D' ∘ₗ F = F ∘ₗ khovanovDifferential R D)
    (hgf : AreChainHomotopic R D D LinearMap.id (g ∘ₗ f)) (h0 : ∀ v, F (g (f v)) = 0)
    {z : KhovanovGenerator D.toUnorientedDiagram → R} (hz : khovanovDifferential R D z = 0) :
    F z ∈ LinearMap.range (khovanovDifferential R D') := by
  obtain ⟨l, hl⟩ := hgf
  have h := congrArg F (LinearMap.congr_fun hl z)
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
    hz, map_zero, add_zero, map_sub, h0, sub_zero] at h
  exact ⟨F (l z), h ▸ LinearMap.congr_fun hF (l z)⟩

/-- A map that commutes with the differentials and vanishes before `g`, where `f ∘ g` is homotopic
to the identity, sends cycles into the image of the differential. -/
theorem apply_mem_range_of_comp_eq_zero'
    {F : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hF : khovanovDifferential R D' ∘ₗ F = F ∘ₗ khovanovDifferential R D)
    (hfg : AreChainHomotopic R D' D' LinearMap.id (f ∘ₗ g)) (h0 : ∀ v, g (F v) = 0)
    {z : KhovanovGenerator D.toUnorientedDiagram → R} (hz : khovanovDifferential R D z = 0) :
    F z ∈ LinearMap.range (khovanovDifferential R D') := by
  obtain ⟨l, hl⟩ := hfg
  have hc : khovanovDifferential R D' (F z) = 0 := by
    rw [← LinearMap.comp_apply, hF, LinearMap.comp_apply, hz, map_zero]
  have h := LinearMap.congr_fun hl (F z)
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.add_apply,
    hc, map_zero, add_zero, h0, sub_zero] at h
  exact ⟨l (F z), h.symm⟩

end Homotopy

theorem sub_smul_comm {F χ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hF : khovanovDifferential R D' ∘ₗ F = F ∘ₗ khovanovDifferential R D)
    (hχ : khovanovDifferential R D' ∘ₗ χ = χ ∘ₗ khovanovDifferential R D) (c : R) :
    khovanovDifferential R D' ∘ₗ (F - c • χ) = (F - c • χ) ∘ₗ khovanovDifferential R D := by
  rw [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp, hF, hχ]

/-- Chain maps that agree up to `c` where a correspondence with an extension pair prescribes them
agree up to `c` and boundaries on cycles. -/
theorem IsExtensionPair.sub_smul_mem_range
    {C : (KhovanovGenerator D.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.toUnorientedDiagram → R) → Prop} {f g : _}
    (hp : IsExtensionPair C f g)
    {F χ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hF : khovanovDifferential R D' ∘ₗ F = F ∘ₗ khovanovDifferential R D)
    (hχ : khovanovDifferential R D' ∘ₗ χ = χ ∘ₗ khovanovDifferential R D) {c : R}
    (h : ∀ v w, C v w → F v = c • w) (hχC : ∀ v w, C v w → χ v = w)
    {z : KhovanovGenerator D.toUnorientedDiagram → R} (hz : khovanovDifferential R D z = 0) :
    F z - c • χ z ∈ LinearMap.range (khovanovDifferential R D') := by
  refine apply_mem_range_of_comp_eq_zero (sub_smul_comm hF hχ c) hp.homotopic_left (fun v => ?_) hz
  obtain ⟨w, hw⟩ := hp.exists_left (f v)
  simp [h _ _ hw, hχC _ _ hw]

/-- The same for the inverse correspondence. -/
theorem IsExtensionPair.sub_smul_mem_range_inv
    {C : (KhovanovGenerator D.toUnorientedDiagram → R) →
      (KhovanovGenerator D'.toUnorientedDiagram → R) → Prop} {f g : _}
    (hp : IsExtensionPair C f g)
    {F χ : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)}
    (hF : khovanovDifferential R D ∘ₗ F = F ∘ₗ khovanovDifferential R D')
    (hχ : khovanovDifferential R D ∘ₗ χ = χ ∘ₗ khovanovDifferential R D') {c : R}
    (h : ∀ v w, C v w → F w = c • v) (hχC : ∀ v w, C v w → χ w = v)
    {z : KhovanovGenerator D'.toUnorientedDiagram → R} (hz : khovanovDifferential R D' z = 0) :
    F z - c • χ z ∈ LinearMap.range (khovanovDifferential R D) := by
  refine apply_mem_range_of_comp_eq_zero (sub_smul_comm hF hχ c) hp.homotopic_right (fun v => ?_) hz
  obtain ⟨x, hx⟩ := hp.exists_right (g v)
  simp [h _ _ hx, hχC _ _ hx]

namespace ReidemeisterMove

variable {m : ReidemeisterMove D D'}
  {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
  {ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
    (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD}

/-- An identity matrix of entries gives the identity of chains, so a formal splitting of the
inclusion of a move undoes it. -/
theorem formalChains_comp_eq_id {E : ∀ B B', StateHom ℤ hD hD' B B'}
    (h : ∀ r (B B₁ : (VirtualTangleDiagram.ofLinkDiagram D).Layer r),
      ∑ A, E (layerState B) (layerState A) ≫ chainEntry ℤ hD' hD ψ r A B₁ =
        chainEntry ℤ hD hD (𝟙 _) r B B₁) :
    formalChains R ψ ∘ₗ entryChains R E = LinearMap.id := by
  rw [← formalChains_id (D := D) (hD := hD)]
  refine LinearMap.ext fun v => ?_
  have key : familyChains R (hD := hD) (hD' := hD) (fun r r' => if r = r' then
      (chainFamily (𝟙 ((VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD)) r r') else 0) =
      formalChains R (hD := hD) (hD' := hD) (𝟙 _) := by
    rw [formalChains]
    congr 1
    funext r r'
    split_ifs with hr
    · rfl
    · exact (chainFamily_of_ne _ hr).symm
  rw [formalChains, entryChains,
    familyChains_comp _ _ id fun r r' h => entryFamily_of_ne E (Ne.symm h), ← key]
  congr 2
  funext r r''
  rw [id]
  split_ifs with hr
  · subst hr
    rw [chainFamily_self, chainFamily_self]
    refine Mat_.hom_ext _ _ fun B B₁ => (Mat_.comp_apply _ _ B B₁).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_) (h r B B₁)
    exact congrArg (· ≫ ψ.f r A B₁) (entryFamily_self E r B A)
  · rw [chainFamily_of_ne ψ hr, Limits.comp_zero]

theorem exists_sign_formalMoveMap (hφ : m.IsFormalMoveMap ℤ hD hD' φ)
    {χ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hχ : m.IsMoveMap R χ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential R D z = 0 →
      formalChains R φ z - (ε : R) • χ z ∈ LinearMap.range (khovanovDifferential R D') := by
  have hP := isPlanar_of_ofLinkDiagram hD
  have hP' := isPlanar_of_ofLinkDiagram hD'
  have hc := formalChains_comm (R := R) φ hP hP'
  cases m with
  | one M =>
    refine ⟨if (M.s : ℕ) % 2 = 0 then 1 else (-1) ^ D.numNegative, ?_, fun z hz => ?_⟩
    · split_ifs
      exacts [.inl rfl, neg_one_pow_eq_or ℤ _]
    obtain ⟨f, g, hp⟩ := M.exists_extensionPair (R := R) hP hP'
    refine hp.sub_smul_mem_range hc hχ.1.2 (fun v w h => ?_) hχ.2 hz
    rw [formalChains_eq_entryChains R hφ, M.entryChains_formalEntry h]
    split_ifs <;> simp
  | two M =>
    refine ⟨(-1) ^ D.numNegative, neg_one_pow_eq_or ℤ _, fun z hz => ?_⟩
    obtain ⟨f, g, hp⟩ := M.exists_extensionPair (R := R) hP'
    refine hp.sub_smul_mem_range hc hχ.1.2 (fun v w h => ?_) hχ.2 hz
    rw [formalChains_eq_entryChains R hφ, M.entryChains_formalEntry h]
    simp
  | three M =>
    refine ⟨1, .inl rfl, fun z hz => ?_⟩
    obtain ⟨f, g, hp⟩ := M.exists_extensionPair (R := R) hP hP'
    refine hp.sub_smul_mem_range hc hχ.1.2 (fun v w h => ?_) hχ.2 hz
    rw [M.formalChains_of_isFormalMoveMap hφ h, Int.cast_one, one_smul]
  | mirrorThree M =>
    refine ⟨1, .inl rfl, fun z hz => ?_⟩
    obtain ⟨F, G, hp⟩ := M.exists_extensionPair (R := R) ((D.isPlanar_rotate_iff _).2 hP)
      ((D'.isPlanar_rotate_iff _).2 hP')
    have hh : AreChainHomotopic R D' D' LinearMap.id (mirrorAdjoint G ∘ₗ mirrorAdjoint F) := by
      have := hp.homotopic_right.mirrorAdjoint hP' hP'
      rwa [mirrorAdjoint_id, mirrorAdjoint_comp] at this
    refine apply_mem_range_of_comp_eq_zero' (sub_smul_comm hc hχ.1.2 _) hh (fun v => ?_) hz
    refine (mirrorEquiv R D).injective (dotProduct_eq _ _ fun y => ?_)
    obtain ⟨x, hx⟩ := hp.exists_right y
    have h₁ := mirrorAdjoint_pairing F ((formalChains R φ - ((1 : ℤ) : R) • χ) v) y
    simp only [mirrorDual_eq, LinearEquiv.coe_coe] at h₁
    rw [h₁, map_zero, zero_dotProduct]
    have e₁ := M.mirrorDual_formalChains_of_isFormalMoveMap (R := R) hφ v hx
    have e₂ := hχ.2 v x _ hx
    simp only [mirrorDual_eq, LinearEquiv.coe_coe] at e₁ e₂
    simp [sub_dotProduct, e₁, e₂]

theorem exists_sign_formalInverseMoveMap (hψ : m.IsFormalInverseMoveMap ℤ hD hD' ψ)
    {χ : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D.toUnorientedDiagram → R)}
    (hχ : m.IsInverseMoveMap R χ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential R D' z = 0 →
      formalChains R ψ z - (ε : R) • χ z ∈ LinearMap.range (khovanovDifferential R D) := by
  have hP := isPlanar_of_ofLinkDiagram hD
  have hP' := isPlanar_of_ofLinkDiagram hD'
  have hc := formalChains_comm (R := R) ψ hP' hP
  have hundo : ∀ {c : R}, c * c = 1 → ∀ {u : KhovanovGenerator D'.toUnorientedDiagram → R}
      {v : KhovanovGenerator D.toUnorientedDiagram → R},
      formalChains R ψ (c • u) = v → formalChains R ψ u = c • v := fun {c} hcc {u v} h => by
    rw [← h, map_smul, smul_smul, hcc, one_smul]
  cases m with
  | one M =>
    refine ⟨if (M.s : ℕ) % 2 = 0 then 1 else (-1) ^ D.numNegative, ?_, fun z hz => ?_⟩
    · split_ifs
      exacts [.inl rfl, neg_one_pow_eq_or ℤ _]
    obtain ⟨f, g, hp⟩ := M.exists_extensionPair (R := R) hP hP'
    refine hp.sub_smul_mem_range_inv hc hχ.1.2 (fun v w h => ?_) hχ.2 hz
    have e := LinearMap.congr_fun
      (formalChains_comp_eq_id (R := R) (IsFormalInverseMoveMap.split_one hψ)) v
    rw [LinearMap.comp_apply, M.entryChains_formalEntry h, LinearMap.id_apply] at e
    refine (hundo ?_ e).trans (by split_ifs <;> simp)
    split_ifs <;> simp [← mul_pow]
  | two M =>
    refine ⟨(-1) ^ D.numNegative, neg_one_pow_eq_or ℤ _, fun z hz => ?_⟩
    obtain ⟨f, g, hp⟩ := M.exists_extensionPair (R := R) hP'
    refine hp.sub_smul_mem_range_inv hc hχ.1.2 (fun v w h => ?_) hχ.2 hz
    have e := LinearMap.congr_fun
      (formalChains_comp_eq_id (R := R) (IsFormalInverseMoveMap.split_two hψ)) v
    rw [LinearMap.comp_apply, M.entryChains_formalEntry h, LinearMap.id_apply] at e
    refine (hundo ?_ e).trans (by simp)
    simp [← mul_pow]
  | three M =>
    refine ⟨1, .inl rfl, fun z hz => ?_⟩
    obtain ⟨f, g, hp⟩ := M.exists_extensionPair (R := R) hP hP'
    refine hp.sub_smul_mem_range_inv hc hχ.1.2 (fun v w h => ?_) hχ.2 hz
    rw [M.formalChains_of_isFormalInverseMoveMap hψ h, Int.cast_one, one_smul]
  | mirrorThree M =>
    refine ⟨1, .inl rfl, fun z hz => ?_⟩
    obtain ⟨F, G, hp⟩ := M.exists_extensionPair (R := R) ((D.isPlanar_rotate_iff _).2 hP)
      ((D'.isPlanar_rotate_iff _).2 hP')
    have hh : AreChainHomotopic R D D LinearMap.id (mirrorAdjoint F ∘ₗ mirrorAdjoint G) := by
      have := hp.homotopic_left.mirrorAdjoint hP hP
      rwa [mirrorAdjoint_id, mirrorAdjoint_comp] at this
    refine apply_mem_range_of_comp_eq_zero' (sub_smul_comm hc hχ.1.2 _) hh (fun w => ?_) hz
    refine (mirrorEquiv R D').injective (dotProduct_eq _ _ fun y => ?_)
    obtain ⟨x, hx⟩ := hp.exists_left y
    have h₁ := mirrorAdjoint_pairing G ((formalChains R ψ - ((1 : ℤ) : R) • χ) w) y
    simp only [mirrorDual_eq, LinearEquiv.coe_coe] at h₁
    rw [h₁, map_zero, zero_dotProduct]
    have e₁ := M.mirrorDual_formalChains_of_isFormalInverseMoveMap (R := R) hψ w hx
    have e₂ := hχ.2 w _ x hx
    simp only [mirrorDual_eq, LinearEquiv.coe_coe] at e₁ e₂
    simp [sub_dotProduct, e₁, e₂]

end ReidemeisterMove

namespace MovieStep

/-- A formal map of a step agrees on cycles with a chain map of it up to sign and boundaries. -/
theorem exists_sign_formalStepMap {step : MovieStep D D'}
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : step.IsFormalStepMap ℤ hD hD' φ)
    {χ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hχ : step.IsStepMap R χ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential R D z = 0 →
      formalChains R φ z - (ε : R) • χ z ∈ LinearMap.range (khovanovDifferential R D') := by
  cases step with
  | relabel M =>
    exact ⟨1, .inl rfl, fun z _ => by simp [formalChains_relabel M hφ, show χ = _ from hχ]⟩
  | move m => exact ReidemeisterMove.exists_sign_formalMoveMap hφ hχ
  | unmove m => exact ReidemeisterMove.exists_sign_formalInverseMoveMap hφ hχ
  | birth => exact ⟨1, .inl rfl, fun z _ => by simp [formalChains_birth hφ, show χ = _ from hχ]⟩
  | death => exact ⟨1, .inl rfl, fun z _ => by simp [formalChains_death hφ, show χ = _ from hχ]⟩
  | saddle _ band =>
    exact ⟨1, .inl rfl, fun z _ => by simp [formalChains_saddle band hφ, show χ = _ from hχ]⟩

end MovieStep

namespace Movie

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {L : Link} {a : ℝ} {V : D.Drawing L}

/-- A formal map of a movie agrees on cycles with a chain map of it up to sign and boundaries. -/
theorem exists_sign_formalMovieMap :
    ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'} {m : Movie T a V b V'}
      {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
      {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
        (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
      {χ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
        (KhovanovGenerator D'.toUnorientedDiagram → R)},
      m.IsFormalMovieMap ℤ hD hD' φ → m.IsMovieMap R χ →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential R D z = 0 →
        formalChains R φ z - (ε : R) • χ z ∈ LinearMap.range (khovanovDifferential R D')
  | _, _, _, _, .nil _, _, φ, χ, hφ, hχ => by
    rw [IsFormalMovieMap] at hφ
    rw [IsMovieMap] at hχ
    subst hφ hχ
    exact ⟨1, .inl rfl, fun z _ => by simp [formalChains_id]⟩
  | _, _, _, V', .cons (W := W) init step _ _ _, hD', φ, χ, hφ, hχ => by
    rw [IsFormalMovieMap] at hφ
    rw [IsMovieMap] at hχ
    obtain ⟨hE, φ₁, φ₂, hφ₁, hφ₂, rfl⟩ := hφ
    obtain ⟨χ₁, χ₂, hχ₁, hχ₂, rfl⟩ := hχ
    obtain ⟨ε₁, he₁, h₁⟩ := exists_sign_formalMovieMap hφ₁ hχ₁
    obtain ⟨ε₂, he₂, h₂⟩ := MovieStep.exists_sign_formalStepMap (R := R) hφ₂ hχ₂
    refine ⟨ε₂ * ε₁, by rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> simp,
      fun z hz => ?_⟩
    obtain ⟨x, hx⟩ := h₁ z hz
    have hcyc : khovanovDifferential R _ (χ₁ z) = 0 := by
      rw [hχ₁.isKhovanovChainMap.differential_apply, hz, map_zero]
    have hsplit : formalChains R (φ₁ ≫ φ₂) z - ((ε₂ * ε₁ : ℤ) : R) • (χ₂ ∘ₗ χ₁) z =
        khovanovDifferential R _ (formalChains R φ₂ x) +
          (ε₁ : R) • (formalChains R φ₂ (χ₁ z) - (ε₂ : R) • χ₂ (χ₁ z)) := by
      have e := LinearMap.congr_fun (formalChains_comm (R := R) φ₂
        (isPlanar_of_ofLinkDiagram hE) (isPlanar_of_ofLinkDiagram hD')) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hx] at e
      rw [e, formalChains_comp]
      simp only [LinearMap.comp_apply, map_sub, map_smul, smul_sub, smul_smul, Int.cast_mul,
        mul_comm (ε₂ : R)]
      abel
    rw [hsplit]
    exact add_mem (LinearMap.mem_range_self _ _) (Submodule.smul_mem _ _ (h₂ _ hcyc))

end Movie

/-- Formal maps that are equal up to homotopy and sign agree on cycles up to sign and chains in the
image of the differential. -/
theorem exists_sign_of_toKobUpToSign_eq
    {φ ψ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (h : (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map ψ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential R D z = 0 →
      formalChains R φ z - (ε : R) • formalChains R ψ z ∈
        LinearMap.range (khovanovDifferential R D') := by
  have hP := isPlanar_of_ofLinkDiagram hD
  have hP' := isPlanar_of_ofLinkDiagram hD'
  have key : ∀ χ, (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map χ →
      ∀ z, khovanovDifferential R D z = 0 →
        formalChains R φ z - formalChains R χ z ∈
          LinearMap.range (khovanovDifferential R D') := fun χ hχ z hz => by
    obtain ⟨l, hl⟩ := exists_formalChains_eq_add (R := R) φ χ hP hP'
      (HomotopyCategory.homotopyOfEq _ _ hχ)
    refine ⟨l z, ?_⟩
    have e := LinearMap.congr_fun hl z
    simpa [hz] using e.symm
  rcases (Quotient.functor_map_eq_iff (signRel _) _ _).1 h with h | h
  · exact ⟨1, .inl rfl, fun z hz => by simpa using key ψ h z hz⟩
  · exact ⟨-1, .inr rfl, fun z hz => by
      simpa [formalChains_neg] using key (-ψ) (h.trans (Functor.map_neg _).symm) z hz⟩

/-- Movies between the same diagrams whose formal maps are equal up to homotopy and sign have
chain maps that agree on cycles up to sign and chains in the image of the differential. -/
theorem exists_sign_movieMap_of_toKobUpToSign_eq {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁}
    {L L' : Link} {a b a' b' : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    {K K' : Link} {W : D.Drawing K} {W' : D'.Drawing K'} {m : Movie T a V b V'}
    {m' : Movie T' a' W b' W'}
    {φ φ' : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {χ χ' : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)}
    (hφ : m.IsFormalMovieMap ℤ hD hD' φ) (hφ' : m'.IsFormalMovieMap ℤ hD hD' φ')
    (h : (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ')
    (hχ : m.IsMovieMap R χ) (hχ' : m'.IsMovieMap R χ') :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential R D z = 0 →
      χ' z - (ε : R) • χ z ∈ LinearMap.range (khovanovDifferential R D') := by
  obtain ⟨ε₁, he₁, h₁⟩ := Movie.exists_sign_formalMovieMap (R := R) hφ hχ
  obtain ⟨ε₂, he₂, h₂⟩ := Movie.exists_sign_formalMovieMap (R := R) hφ' hχ'
  obtain ⟨ε, he, h₀⟩ := exists_sign_of_toKobUpToSign_eq (R := R) h.symm
  refine ⟨ε₂ * ε * ε₁, by
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he with rfl | rfl <;> simp,
    fun z hz => ?_⟩
  have hc : ((ε₂ : R) * ε₂) = 1 := by rcases he₂ with rfl | rfl <;> simp
  have key : χ' z - ((ε₂ * ε * ε₁ : ℤ) : R) • χ z =
      (ε₂ : R) • (formalChains R φ' z - (ε : R) • formalChains R φ z) -
        (ε₂ : R) • (formalChains R φ' z - (ε₂ : R) • χ' z) +
        ((ε₂ : R) * ε) • (formalChains R φ z - (ε₁ : R) • χ z) := by
    simp only [smul_sub, smul_smul, hc, one_smul, Int.cast_mul]
    abel
  rw [key]
  exact add_mem (sub_mem (Submodule.smul_mem _ _ (h₀ z hz)) (Submodule.smul_mem _ _ (h₂ z hz)))
    (Submodule.smul_mem _ _ (h₁ z hz))

end Canon.LinkHomology

end

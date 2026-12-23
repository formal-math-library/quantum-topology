import Canon.Lemmas.Soergel.Yified.Box

/-!
# The homology of two twisted actions over the ground ring and over the polynomial ring

For a complex `M` that is free as a right module, restricting a cochain of `boxtimes M N` to the
sets of indices that contain all the inner variables and projecting it to `M.tensor N` gives an
isomorphism on Hochschild cohomology. It carries the operators that descend to the tensor product
to the induced ones, and so identifies the homology of `Soergel.TwistedAction.boxD` with that of
the tensor product of the twisted actions.

## Main results

* `Soergel.BimoduleComplex.exists_koszulOn_eq`: acyclicity for a regular sequence.
* `Soergel.TwistedAction.exists_boxEquiv`: the isomorphism of the homologies.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Acyclic

variable (P : BimoduleComplex k n)

/-- The sum of the images of the operators `theta` of a set of variables. -/
def thetaRange (U : Finset (Fin n)) : Submodule k P.carrier :=
  ⨆ s ∈ U, LinearMap.range (P.theta s)

theorem theta_mem_thetaRange_of_mem {U : Finset (Fin n)} {s : Fin n} (hs : s ∈ U)
    (x : P.carrier) : P.theta s x ∈ P.thetaRange U :=
  Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨x, rfl⟩)

theorem theta_mem_thetaRange {U : Finset (Fin n)} (i : Fin n) {x : P.carrier}
    (hx : x ∈ P.thetaRange U) : P.theta i x ∈ P.thetaRange U := by
  have h : P.thetaRange U ≤ (P.thetaRange U).comap (P.theta i) := by
    refine iSup₂_le fun s hs => ?_
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap, P.theta_comm_apply i s y]
    exact P.theta_mem_thetaRange_of_mem hs _
  exact h hx

theorem koszulOn_univ_apply (φ : P.KoszulCochains Finset.univ)
    (I : {I : Finset (Fin n) // I ⊆ Finset.univ}) :
    P.koszulOn Finset.univ φ I =
      ∑ i, P.theta i (P.exteriorMul Finset.univ i φ I) := by
  simp [koszulOn, componentwise_apply]

/-- For a regular sequence `U`, the Koszul complex restricted to the sets containing `U`, with
values modulo the images of `U`, has the cohomology of the whole complex: the cocycles that
vanish there are coboundaries of such cochains. -/
theorem exists_koszulOn_eq (U : Finset (Fin n))
    (hreg : ∀ s ∈ U, ∀ x, P.theta s x ∈ P.thetaRange (U.filter fun t => s < t) →
      x ∈ P.thetaRange (U.filter fun t => s < t))
    (φ : P.KoszulCochains Finset.univ) (hφ : P.koszulOn Finset.univ φ = 0)
    (hU : ∀ I, U ⊆ I.1 → φ I ∈ P.thetaRange U) :
    ∃ ψ, P.koszulOn Finset.univ ψ = φ ∧ ∀ I, U ⊆ I.1 → ψ I ∈ P.thetaRange U := by
  induction U using Finset.induction_on_min generalizing φ with
  | empty =>
    refine ⟨0, ?_, fun I _ => zero_mem _⟩
    rw [map_zero]
    funext I
    have h := hU I (Finset.empty_subset _)
    simp [thetaRange] at h
    exact h.symm
  | insert a U ha ih =>
    have haU : a ∉ U := fun h => lt_irrefl a (ha a h)
    have hfilter : (insert a U).filter (fun t => a < t) = U := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a), Finset.filter_true_of_mem ha]
    have hreg' : ∀ s ∈ U, ∀ x, P.theta s x ∈ P.thetaRange (U.filter fun t => s < t) →
        x ∈ P.thetaRange (U.filter fun t => s < t) := fun s hs x => by
      have := hreg s (Finset.mem_insert_of_mem hs) x
      rwa [Finset.filter_insert, if_neg (ha s hs).le.not_gt] at this
    have ha' : ∀ x, P.theta a x ∈ P.thetaRange U → x ∈ P.thetaRange U := fun x => by
      have := hreg a (Finset.mem_insert_self a U) x
      rwa [hfilter] at this
    have hsplit : P.thetaRange (insert a U) = LinearMap.range (P.theta a) ⊔ P.thetaRange U :=
      Finset.iSup_insert a U _
    have hy : ∀ I : {I : Finset (Fin n) // I ⊆ Finset.univ}, ∃ y : P.carrier,
        insert a U ⊆ I.1 → φ I - P.theta a y ∈ P.thetaRange U := by
      intro I
      by_cases hI : insert a U ⊆ I.1
      · obtain ⟨_, ⟨y, rfl⟩, z, hz, h⟩ := Submodule.mem_sup.mp (hsplit ▸ hU I hI)
        exact ⟨y, fun _ => by rwa [← h, add_sub_cancel_left]⟩
      · exact ⟨0, fun h => absurd h hI⟩
    choose y hy using hy
    let ψ₀ : P.KoszulCochains Finset.univ := fun J =>
      if a ∉ J.1 ∧ U ⊆ J.1 then
        koszulSign (insert a J.1) a • y ⟨insert a J.1, Finset.subset_univ _⟩
      else 0
    have hterm : ∀ I : {I : Finset (Fin n) // I ⊆ Finset.univ}, insert a U ⊆ I.1 →
        P.koszulOn Finset.univ ψ₀ I = P.theta a (y I) := by
      intro I hI
      rw [koszulOn_univ_apply, Finset.sum_eq_single a]
      · have hA : a ∈ I.1 := hI (Finset.mem_insert_self a U)
        have hsub : U ⊆ I.1.erase a :=
          Finset.subset_erase.mpr ⟨fun t ht => hI (Finset.mem_insert_of_mem ht), haU⟩
        rw [exteriorMul_apply, if_pos hA]
        simp only [ψ₀]
        rw [if_pos ⟨Finset.notMem_erase a _, hsub⟩, smul_smul]
        simp only [Finset.insert_erase hA]
        rw [koszulSign_sq_eq_one, one_smul]
      · intro i _ hi
        rw [exteriorMul_apply]
        split
        · have : a ∈ I.1.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hi, hI (Finset.mem_insert_self a U)⟩
          simp [ψ₀, this]
        · exact map_zero _
      · exact fun h => absurd (Finset.mem_univ a) h
    have hcoc : P.koszulOn Finset.univ (φ - P.koszulOn Finset.univ ψ₀) = 0 := by
      rw [map_sub, hφ, ← Module.End.mul_apply, koszulOn_mul_self, LinearMap.zero_apply, sub_zero]
    have hrest : ∀ I, U ⊆ I.1 → (φ - P.koszulOn Finset.univ ψ₀) I ∈ P.thetaRange U := by
      set φ' := φ - P.koszulOn Finset.univ ψ₀ with hφ'
      have htop : ∀ I, insert a U ⊆ I.1 → φ' I ∈ P.thetaRange U := fun I hI => by
        rw [hφ', Pi.sub_apply, hterm I hI]
        exact hy I hI
      intro I hI
      by_cases hA : a ∈ I.1
      · exact htop I (Finset.insert_subset hA hI)
      have h := congrFun hcoc ⟨insert a I.1, Finset.subset_univ _⟩
      rw [koszulOn_univ_apply, Pi.zero_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a), exteriorMul_apply,
        if_pos (Finset.mem_insert_self a I.1), add_eq_zero_iff_eq_neg] at h
      simp only [Finset.erase_insert hA, map_zsmul] at h
      have hmem : koszulSign (insert a I.1) a • P.theta a (φ' I) ∈ P.thetaRange U := by
        rw [h]
        refine neg_mem (sum_mem fun i hi => ?_)
        obtain ⟨hia, -⟩ := Finset.mem_erase.mp hi
        by_cases hiU : i ∈ U
        · exact P.theta_mem_thetaRange_of_mem hiU _
        refine P.theta_mem_thetaRange i ?_
        rw [exteriorMul_apply]
        split
        · exact zsmul_mem (htop _ (Finset.subset_erase.mpr
            ⟨Finset.insert_subset_insert a hI,
              fun h' => (Finset.mem_insert.mp h').elim hia hiU⟩)) _
        · exact zero_mem _
      refine ha' _ ?_
      have := zsmul_mem hmem (koszulSign (insert a I.1) a)
      rwa [smul_smul, koszulSign_sq_eq_one, one_smul] at this
    obtain ⟨ψ₁, hψ₁, hψ₁U⟩ := ih hreg' _ hcoc hrest
    refine ⟨ψ₀ + ψ₁, by rw [map_add, hψ₁, add_sub_cancel], fun I hI => ?_⟩
    rw [Pi.add_apply]
    refine add_mem ?_ ?_
    · simp [ψ₀, hI (Finset.mem_insert_self a U)]
    · rw [hsplit]
      exact Submodule.mem_sup_right
        (hψ₁U I fun t ht => hI (Finset.mem_insert_of_mem ht))

end Acyclic

section Projection

variable (P : BimoduleComplex k n)

/-- The component of tridegree `(a, j, b)` of a cochain. -/
def cochainProj (a j b : ℤ) : Module.End k (P.KoszulCochains Finset.univ) :=
  LinearMap.pi fun I =>
    if (I.1.card : ℤ) = j then
      Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a + 2 * j, b) ∘ₗ
        LinearMap.proj I
    else 0

theorem cochainProj_apply (a j b : ℤ) (φ : P.KoszulCochains Finset.univ)
    (I : {I : Finset (Fin n) // I ⊆ Finset.univ}) :
    P.cochainProj a j b φ I = if (I.1.card : ℤ) = j then
      Internal.proj (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a + 2 * j, b) (φ I)
    else 0 := by
  rw [cochainProj, LinearMap.pi_apply]
  split <;> rfl

theorem cochainProj_mem (a j b : ℤ) (φ : P.KoszulCochains Finset.univ) :
    P.cochainProj a j b φ ∈ P.koszulPiece Finset.univ a j b := by
  rw [mem_koszulPiece]
  intro I
  rw [cochainProj_apply]
  split
  · next h =>
    exact ⟨Internal.proj_mem (fun p : ℤ × ℤ => P.piece p.1 p.2) P.isInternal (a + 2 * j, b) _,
      fun h' => absurd h h'⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

/-- A linear map that shifts the degrees commutes with the projections onto the pieces. -/
theorem proj_map_shift {Q : BimoduleComplex k n} {m : ℕ} {R : BimoduleComplex k m}
    (f : Q.carrier →ₗ[k] R.carrier) {s t : ℤ}
    (hf : ∀ a b x, x ∈ Q.piece a b → f x ∈ R.piece (a + s) (b + t)) (a b : ℤ) (x : Q.carrier) :
    Internal.proj (fun p : ℤ × ℤ => R.piece p.1 p.2) R.isInternal (a + s, b + t) (f x) =
      f (Internal.proj (fun p : ℤ × ℤ => Q.piece p.1 p.2) Q.isInternal (a, b) x) := by
  refine LinearMap.congr_fun (f := Internal.proj (fun p : ℤ × ℤ => R.piece p.1 p.2) R.isInternal
    (a + s, b + t) ∘ₗ f) (g := f ∘ₗ Internal.proj (fun p : ℤ × ℤ => Q.piece p.1 p.2)
      Q.isInternal (a, b)) ?_ x
  refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => Q.piece p.1 p.2) Q.isInternal ?_
  rintro ⟨a', b'⟩ y hy
  simp only [LinearMap.comp_apply]
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Internal.proj_of_mem (fun p : ℤ × ℤ => R.piece p.1 p.2) R.isInternal
      (i := (a + s, b + t)) (hf a b y hy),
      Internal.proj_of_mem (fun p : ℤ × ℤ => Q.piece p.1 p.2) Q.isInternal (i := (a, b)) hy]
  · have h' : ((a + s, b + t) : ℤ × ℤ) ≠ (a' + s, b' + t) := by
      simpa using h
    rw [Internal.proj_of_mem_ne (fun p : ℤ × ℤ => R.piece p.1 p.2) R.isInternal h'
      (hf a' b' y hy),
      Internal.proj_of_mem_ne (fun p : ℤ × ℤ => Q.piece p.1 p.2) Q.isInternal h
        (j := (a', b')) hy, map_zero]

theorem koszulOn_cochainProj (a j b : ℤ) (φ : P.KoszulCochains Finset.univ) :
    P.koszulOn Finset.univ (P.cochainProj a j b φ) =
      P.cochainProj a (j + 1) b (P.koszulOn Finset.univ φ) := by
  funext I
  rw [koszulOn_univ_apply, cochainProj_apply, koszulOn_univ_apply]
  have hc : ∀ i ∈ I.1, ((I.1.erase i).card : ℤ) + 1 = I.1.card := fun i hi => by
    exact_mod_cast Finset.card_erase_add_one hi
  split
  · next hI =>
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exteriorMul_apply, exteriorMul_apply]
    split
    · next hi =>
      have := hc i hi
      rw [cochainProj_apply, if_pos (by linarith), map_zsmul, map_zsmul, map_zsmul,
        ← proj_map_shift (Q := P) (R := P) (P.theta i) (s := 2) (t := 0)
          (fun a b x hx => by simpa using P.theta_mem i hx) (a + 2 * j) b,
        add_zero, show a + 2 * j + 2 = a + 2 * (j + 1) by ring]
    · simp
  · next hI =>
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [exteriorMul_apply]
    split
    · next hi =>
      have := hc i hi
      rw [cochainProj_apply, if_neg (fun h => hI (by linarith)), smul_zero, map_zero]
    · exact map_zero _

end Projection

section Boxtimes

variable {M N : BimoduleComplex k n}

/-- A set of outer indices of `boxtimes M N` together with all the inner ones. -/
def withInner (J : Finset (Fin n)) : {I : Finset (Fin (n + n)) // I ⊆ Finset.univ} :=
  ⟨J.map (Fin.castAddEmb n) ∪ Finset.univ.map (Fin.natAddEmb n), Finset.subset_univ _⟩

theorem castAdd_ne_natAdd (q t : Fin n) : Fin.castAdd n q ≠ Fin.natAdd n t :=
  Fin.ne_of_val_ne (by simp; omega)

theorem castAdd_mem_withInner {J : Finset (Fin n)} {q : Fin n} :
    Fin.castAdd n q ∈ (withInner J).1 ↔ q ∈ J := by
  simp only [withInner, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply, Finset.mem_univ, true_and, (castAdd_ne_natAdd q _).symm,
    Fin.castAdd_inj, exists_eq_right, exists_false, or_false]

theorem natAdd_mem_withInner (J : Finset (Fin n)) (q : Fin n) :
    Fin.natAdd n q ∈ (withInner J).1 :=
  Finset.mem_union_right _ (Finset.mem_map_of_mem (Fin.natAddEmb n) (Finset.mem_univ q))

theorem card_withInner (J : Finset (Fin n)) : (withInner J).1.card = J.card + n := by
  rw [withInner, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  simp only [Finset.disjoint_left, Finset.mem_map]
  rintro _ ⟨q, -, rfl⟩ ⟨t, -, h⟩
  exact castAdd_ne_natAdd q t h.symm

theorem withInner_erase (J : Finset (Fin n)) (q : Fin n) :
    (withInner J).1.erase (Fin.castAdd n q) = (withInner (J.erase q)).1 := by
  ext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp [castAdd_mem_withInner]
  · exact iff_of_true (Finset.mem_erase.mpr
      ⟨(castAdd_ne_natAdd q t).symm, natAdd_mem_withInner J t⟩) (natAdd_mem_withInner _ t)

theorem koszulSign_withInner (J : Finset (Fin n)) (q : Fin n) :
    koszulSign (withInner J).1 (Fin.castAdd n q) = koszulSign J q := by
  rw [koszulSign, koszulSign]
  congr 1
  rw [← Finset.card_map (Fin.castAddEmb n) (s := J.filter fun i => i < q)]
  refine congrArg Finset.card (Finset.ext fun i => Fin.addCases (fun t => ?_) (fun t => ?_) i)
  · simp only [Finset.mem_filter, castAdd_mem_withInner, Finset.mem_map, Fin.castAddEmb_apply,
      Fin.castAdd_inj, exists_eq_right]
    exact Iff.rfl
  · refine iff_of_false ?_ ?_
    · simp only [Finset.mem_filter, not_and, Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
      omega
    · simp only [Finset.mem_map]
      rintro ⟨a, -, h⟩
      exact castAdd_ne_natAdd a t h

variable (M N) in
/-- The projection of the carrier of `boxtimes M N` onto that of `M.tensor N`. -/
def boxQuot : (boxtimes M N).carrier →ₗ[k] (M.tensor N).carrier :=
  (tensorKer M N).mkQ

variable (M N) in
/-- The cochains of `boxtimes M N` on the sets containing all inner indices, projected to the
tensor product over the polynomial ring. -/
def boxProjection :
    (boxtimes M N).KoszulCochains Finset.univ →ₗ[k] (M.tensor N).KoszulCochains Finset.univ :=
  LinearMap.pi fun J => boxQuot M N ∘ₗ LinearMap.proj (withInner J.1)

theorem boxProjection_apply (φ : (boxtimes M N).KoszulCochains Finset.univ)
    (J : {J : Finset (Fin n) // J ⊆ Finset.univ}) :
    boxProjection M N φ J = boxQuot M N (φ (withInner J.1)) :=
  rfl

theorem boxProjection_componentwise (g : Module.End k (boxtimes M N).carrier)
    (g' : Module.End k (M.tensor N).carrier)
    (hg : ∀ v, g' (boxQuot M N v) = boxQuot M N (g v))
    (φ : (boxtimes M N).KoszulCochains Finset.univ) :
    boxProjection M N ((boxtimes M N).componentwise Finset.univ g φ) =
      (M.tensor N).componentwise Finset.univ g' (boxProjection M N φ) :=
  funext fun _ => (hg _).symm

theorem boxProjection_exteriorMul (q : Fin n) (φ : (boxtimes M N).KoszulCochains Finset.univ) :
    boxProjection M N ((boxtimes M N).exteriorMul Finset.univ (Fin.castAdd n q) φ) =
      (M.tensor N).exteriorMul Finset.univ q (boxProjection M N φ) := by
  funext J
  rw [boxProjection_apply, exteriorMul_apply, exteriorMul_apply]
  simp only [castAdd_mem_withInner]
  split
  · rw [koszulSign_withInner, map_zsmul, boxProjection_apply]
    simp only [withInner_erase]
  · exact map_zero _

theorem boxProjection_koszulOn (φ : (boxtimes M N).KoszulCochains Finset.univ) :
    boxProjection M N ((boxtimes M N).koszulOn Finset.univ φ) =
      (M.tensor N).koszulOn Finset.univ (boxProjection M N φ) := by
  simp only [koszulOn, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := Finset.univ)
    (f := fun q : Fin n => boxProjection M N ((boxtimes M N).componentwise Finset.univ
      ((boxtimes M N).theta (Fin.natAdd n q))
        ((boxtimes M N).exteriorMul Finset.univ (Fin.natAdd n q) φ))) (fun q _ => ?_), add_zero]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [boxProjection_componentwise _ ((M.tensor N).theta q) fun v => ?_,
      boxProjection_exteriorMul]
    rw [boxtimes_theta_castAdd]
    rfl
  · funext J
    rw [boxProjection_apply, componentwise_apply, boxtimes_theta_natAdd, Pi.zero_apply]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rw [tensorKer_eq_iSup_range_innerTheta]
    exact Submodule.mem_iSup_of_mem q ⟨_, rfl⟩

theorem boxProjection_mem {a j b : ℤ} {φ : (boxtimes M N).KoszulCochains Finset.univ}
    (hφ : φ ∈ (boxtimes M N).koszulPiece Finset.univ a (j + n) b) :
    boxProjection M N φ ∈ (M.tensor N).koszulPiece Finset.univ (a + 2 * n) j b := by
  rw [mem_koszulPiece] at hφ ⊢
  intro J
  rw [boxProjection_apply]
  refine ⟨?_, fun hJ => ?_⟩
  · rw [show a + 2 * n + 2 * j = a + 2 * (j + n) by ring]
    exact (tensorPiece_eq_map M N _ b).ge (Submodule.mem_map_of_mem (hφ _).1)
  · rw [(hφ _).2 (by rw [card_withInner]; push_cast; simpa using hJ), map_zero]

theorem boxProjection_cochainProj {a j b : ℤ} {φ : (boxtimes M N).KoszulCochains Finset.univ}
    (hφ : boxProjection M N φ ∈ (M.tensor N).koszulPiece Finset.univ (a + 2 * n) j b) :
    boxProjection M N ((boxtimes M N).cochainProj a (j + n) b φ) = boxProjection M N φ := by
  rw [mem_koszulPiece] at hφ
  funext J
  rw [boxProjection_apply, cochainProj_apply, card_withInner]
  split
  · have h := proj_map_shift (Q := boxtimes M N) (R := M.tensor N) (boxQuot M N) (s := 0) (t := 0)
      (fun a b x hx => by
        rw [add_zero, add_zero]
        exact (tensorPiece_eq_map M N a b).ge (Submodule.mem_map_of_mem hx))
      (a + 2 * (j + n)) b (φ (withInner J.1))
    rw [← h, add_zero, add_zero]
    refine Internal.proj_of_mem (fun p : ℤ × ℤ => (M.tensor N).piece p.1 p.2)
      (M.tensor N).isInternal (i := (a + 2 * (j + n), b)) ?_
    rw [show a + 2 * (j + n) = a + 2 * n + 2 * j by ring]
    exact (hφ J).1
  · next hJ =>
    rw [map_zero, (hφ J).2 (fun h => hJ (by push_cast; linarith))]

theorem boxProjection_surjective : Function.Surjective (boxProjection M N) := by
  intro g
  have hs : Function.Surjective (boxQuot M N) := (tensorKer M N).mkQ_surjective
  choose y hy using fun J => hs (g J)
  refine ⟨fun I => y ⟨Finset.univ.filter fun q => Fin.castAdd n q ∈ I.1, Finset.subset_univ _⟩,
    funext fun J => ?_⟩
  rw [boxProjection_apply, hy]
  exact congrArg g (Subtype.ext (by ext q; simp [castAdd_mem_withInner]))

theorem thetaRange_inner (T : Finset (Fin n)) :
    (boxtimes M N).thetaRange (T.map (Fin.natAddEmb n)) =
      ⨆ s ∈ T, LinearMap.range (innerTheta M N s) := by
  simp only [thetaRange, Finset.map_eq_image, Finset.iSup_finset_image, Fin.natAddEmb_apply,
    boxtimes_theta_natAdd]
  rfl

theorem boxProjection_eq_zero_iff {φ : (boxtimes M N).KoszulCochains Finset.univ} :
    boxProjection M N φ = 0 ↔
      ∀ I, (Finset.univ : Finset (Fin n)).map (Fin.natAddEmb n) ⊆ I.1 →
        φ I ∈ (boxtimes M N).thetaRange (Finset.univ.map (Fin.natAddEmb n)) := by
  rw [thetaRange_inner, show (⨆ s ∈ (Finset.univ : Finset (Fin n)),
      LinearMap.range (innerTheta M N s)) = tensorKer M N by
    simp [tensorKer_eq_iSup_range_innerTheta]]
  constructor
  · intro h I hI
    have hI' : I = withInner (Finset.univ.filter fun q => Fin.castAdd n q ∈ I.1) :=
      Subtype.ext (by
        ext i
        refine Fin.addCases (fun t => ?_) (fun t => ?_) i
        · simp [castAdd_mem_withInner]
        · exact iff_of_true (hI (Finset.mem_map_of_mem (Fin.natAddEmb n) (Finset.mem_univ t)))
            (natAdd_mem_withInner _ t))
    rw [hI']
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun h ⟨_, Finset.subset_univ _⟩)
  · exact fun h => funext fun J => (Submodule.Quotient.mk_eq_zero _).mpr
      (h _ Finset.subset_union_right)

/-- A cocycle of `boxtimes M N` killed by the projection is the coboundary of such a cochain. -/
theorem exists_koszulOn_eq_of_boxProjection_eq_zero (hM : M.RightFree)
    {φ : (boxtimes M N).KoszulCochains Finset.univ}
    (hφ : (boxtimes M N).koszulOn Finset.univ φ = 0) (h : boxProjection M N φ = 0) :
    ∃ ψ, (boxtimes M N).koszulOn Finset.univ ψ = φ ∧ boxProjection M N ψ = 0 := by
  let U := (Finset.univ : Finset (Fin n)).map (Fin.natAddEmb n)
  have hreg : ∀ s ∈ U, ∀ x,
      (boxtimes M N).theta s x ∈ (boxtimes M N).thetaRange (U.filter fun t => s < t) →
        x ∈ (boxtimes M N).thetaRange (U.filter fun t => s < t) := by
    intro s hs x
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hs
    have hU : U.filter (fun t => Fin.natAddEmb n j < t) = (Finset.Ioi j).map (Fin.natAddEmb n) := by
      rw [Finset.filter_map]
      congr 1
      ext t
      simp
    rw [hU, thetaRange_inner, Fin.natAddEmb_apply, boxtimes_theta_natAdd]
    exact innerTheta_regular M N hM j x
  obtain ⟨ψ, h₁, h₂⟩ := (boxtimes M N).exists_koszulOn_eq U hreg φ hφ
    (boxProjection_eq_zero_iff.mp h)
  exact ⟨ψ, h₁, boxProjection_eq_zero_iff.mpr h₂⟩

theorem exists_cocycle_lift (hM : M.RightFree) {g : (M.tensor N).KoszulCochains Finset.univ}
    (hg : (M.tensor N).koszulOn Finset.univ g = 0) :
    ∃ φ, (boxtimes M N).koszulOn Finset.univ φ = 0 ∧ boxProjection M N φ = g := by
  obtain ⟨φ, rfl⟩ := boxProjection_surjective g
  obtain ⟨ψ, h₁, h₂⟩ := exists_koszulOn_eq_of_boxProjection_eq_zero hM
    (φ := (boxtimes M N).koszulOn Finset.univ φ)
    (by rw [← Module.End.mul_apply, koszulOn_mul_self, LinearMap.zero_apply])
    ((boxProjection_koszulOn φ).trans hg)
  exact ⟨φ - ψ, by rw [map_sub, h₁, sub_self], by rw [map_sub, h₂, sub_zero]⟩

variable (M N) in
/-- The map of Hochschild cohomology induced by the projection. -/
def boxHochschildMap :
    (boxtimes M N).HochschildTotal Finset.univ →ₗ[k] (M.tensor N).HochschildTotal Finset.univ :=
  OperatorHomology.map (D := (boxtimes M N).koszulOn Finset.univ)
    (E := (M.tensor N).koszulOn Finset.univ) (boxProjection M N)
    (LinearMap.ext fun φ => (boxProjection_koszulOn φ).symm)

theorem boxHochschildMap_bijective (hM : M.RightFree) :
    Function.Bijective (boxHochschildMap M N) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨φ, rfl⟩ := boxProjection_surjective g
    obtain ⟨ψ, h₁, -⟩ := exists_koszulOn_eq_of_boxProjection_eq_zero hM
      (φ := v.1 - (boxtimes M N).koszulOn Finset.univ φ)
      (by rw [map_sub, LinearMap.mem_ker.mp v.2, ← Module.End.mul_apply, koszulOn_mul_self,
        LinearMap.zero_apply, sub_zero])
      (by rw [map_sub, boxProjection_koszulOn, sub_eq_zero]; exact hg.symm)
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨φ + ψ, by rw [map_add, h₁]; exact add_sub_cancel _ _⟩
  · intro z
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨φ, h₁, h₂⟩ := exists_cocycle_lift hM (LinearMap.mem_ker.mp v.2)
    exact ⟨Submodule.Quotient.mk ⟨φ, LinearMap.mem_ker.mpr h₁⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext h₂)⟩

variable (N) in
/-- The isomorphism of Hochschild cohomologies for a complex that is free as a right module. -/
def boxHochschildEquiv (hM : M.RightFree) :
    (boxtimes M N).HochschildTotal Finset.univ ≃ₗ[k] (M.tensor N).HochschildTotal Finset.univ :=
  LinearEquiv.ofBijective (boxHochschildMap M N) (boxHochschildMap_bijective hM)

theorem map_hochschildPiece_boxHochschildEquiv (hM : M.RightFree) (a j b : ℤ) :
    ((boxtimes M N).hochschildPiece Finset.univ a (j + n) b).map
        (boxHochschildEquiv N hM).toLinearMap =
      (M.tensor N).hochschildPiece Finset.univ (a + 2 * n) j b := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨⟨boxProjection M N v.1, by
      rw [LinearMap.mem_ker, ← boxProjection_koszulOn, LinearMap.mem_ker.mp v.2, map_zero]⟩,
      boxProjection_mem hv, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hz
    obtain ⟨φ, h₁, h₂⟩ := exists_cocycle_lift hM (LinearMap.mem_ker.mp v.2)
    refine ⟨_, ⟨⟨(boxtimes M N).cochainProj a (j + n) b φ, by
      rw [LinearMap.mem_ker, koszulOn_cochainProj, h₁, map_zero]⟩,
      cochainProj_mem _ _ _ _ φ, rfl⟩, ?_⟩
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact (boxProjection_cochainProj (h₂.symm ▸ hv)).trans h₂

theorem boxHochschildEquiv_hochschildEnd (hM : M.RightFree) (g : (boxtimes M N).biCentralizer)
    (g' : (M.tensor N).biCentralizer)
    (hg : ∀ v, g'.1 (boxQuot M N v) = boxQuot M N (g.1 v)) :
    (boxHochschildEquiv N hM).toLinearMap ∘ₗ (boxtimes M N).hochschildEnd Finset.univ g =
      (M.tensor N).hochschildEnd Finset.univ g' ∘ₗ (boxHochschildEquiv N hM).toLinearMap :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (boxProjection_componentwise g.1 g'.1 hg v.1)))

theorem boxHochschildEquiv_hochschildWedge (hM : M.RightFree) (q : Fin n) :
    (boxHochschildEquiv N hM).toLinearMap ∘ₗ
        (boxtimes M N).hochschildWedge Finset.univ (Fin.castAdd n q) =
      (M.tensor N).hochschildWedge Finset.univ q ∘ₗ (boxHochschildEquiv N hM).toLinearMap :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (boxProjection_exteriorMul q v.1)))

end Boxtimes

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)}

theorem mkQ_boxXi (T : TwistedAction M σ) (T' : TwistedAction N τ) (i : Fin n)
    (v : M.carrier ⊗[k] N.carrier) :
    (T.tensor T').ξ i (boxQuot M N v) = boxQuot M N ((T.boxXi T' i).1 v) := by
  refine LinearMap.congr_fun (f := (T.tensor T').ξ i ∘ₗ boxQuot M N)
    (g := boxQuot M N ∘ₗ (T.boxXi T' i).1) ?_ v
  exact TensorProduct.ext' fun m m' => rfl

theorem lTensor_extensionDifferential {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (lab : Fin n → ι) {d : Module.End k V}
    {ξ : Fin n → Module.End k V} {d' : Module.End k W} {ξ' : Fin n → Module.End k W}
    (hd : f ∘ₗ d = d' ∘ₗ f) (hξ : ∀ i, f ∘ₗ ξ i = ξ' i ∘ₗ f) :
    LinearMap.lTensor (MvPolynomial ι k) f ∘ₗ extensionDifferential lab d ξ =
      extensionDifferential lab d' ξ' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) f := by
  refine TensorProduct.ext' fun p v => ?_
  have h : ∀ i, f (ξ i v) = ξ' i (f v) := fun i => LinearMap.congr_fun (hξ i) v
  simp [extensionDifferential, scalarEnd_tmul, coeffMulX, coeffEnd_tmul, h,
    show f (d v) = d' (f v) from LinearMap.congr_fun hd v]

/-- The homology of two twisted actions on `boxtimes M N` is the homology of their tensor product
over the polynomial ring, if `M` is free as a right module. -/
theorem exists_boxEquiv (T : TwistedAction M σ) (T' : TwistedAction N τ) (hM : M.RightFree)
    (lab : Fin n → ι) :
    ∃ e : OperatorHomology (T.boxD T' lab) ≃ₗ[k] (T.tensor T').LabelledHomology lab,
      (∀ a j b : ℤ, (yHomologyPiece (T.boxD T' lab) a (j + n) b).map e.toLinearMap =
        (T.tensor T').labelledPiece lab (a + 2 * n) j b) ∧
      (∃ h, e.toLinearMap = OperatorHomology.map
        (LinearMap.lTensor (MvPolynomial ι k) (boxHochschildEquiv N hM).toLinearMap) h) ∧
      (∀ c (hc : Commute (T.boxD T' lab) (coeffMulX _ c)),
        e.toLinearMap ∘ₗ OperatorHomology.act _ hc =
          (T.tensor T').labelledY lab c ∘ₗ e.toLinearMap) ∧
      (∀ i, e.toLinearMap ∘ₗ T.boxTheta T' lab (Fin.castAdd n i) =
        (T.tensor T').labelledTheta lab i ∘ₗ e.toLinearMap) ∧
      ∀ (g : (boxtimes M N).biCentralizer) (g' : (M.tensor N).biCentralizer),
        (∀ v, g'.1 ((tensorKer M N).mkQ v) = (tensorKer M N).mkQ (g.1 v)) →
        ∀ (h : Commute (T.boxD T' lab)
            (scalarEnd ι ((boxtimes M N).hochschildEnd Finset.univ g)))
          (h' : Commute ((T.tensor T').labelledD lab)
            (scalarEnd ι ((M.tensor N).hochschildEnd Finset.univ g'))),
          e.toLinearMap ∘ₗ OperatorHomology.act _ h =
            OperatorHomology.act _ h' ∘ₗ e.toLinearMap := by
  let e₀ := boxHochschildEquiv N hM
  let F := LinearEquiv.lTensor (MvPolynomial ι k) e₀
  have hF : (T.tensor T').labelledD lab ∘ₗ F.toLinearMap = F.toLinearMap ∘ₗ T.boxD T' lab :=
    (lTensor_extensionDifferential e₀.toLinearMap lab
      (boxHochschildEquiv_hochschildEnd hM
        ⟨(boxtimes M N).d, d_mem_biCentralizer (boxtimes M N)⟩
        ⟨(M.tensor N).d, d_mem_biCentralizer (M.tensor N)⟩ fun _ => rfl)
      fun i => boxHochschildEquiv_hochschildEnd hM (T.boxXi T' i)
        ⟨(T.tensor T').ξ i, (T.tensor T').xi_mem_biCentralizer i⟩ (T.mkQ_boxXi T' i)).symm
  have hF' : T.boxD T' lab ∘ₗ F.symm.toLinearMap = F.symm.toLinearMap ∘ₗ
      (T.tensor T').labelledD lab := LinearMap.ext fun t => F.injective <| by
    simpa using (LinearMap.congr_fun hF (F.symm t)).symm
  let e := OperatorHomology.mapEquiv F.toLinearMap F.symm.toLinearMap hF hF' 0 0 (by simp) 0 0
    (by simp)
  have hscalar : ∀ {f : Module.End k ((boxtimes M N).HochschildTotal Finset.univ)}
      {f' : Module.End k ((M.tensor N).HochschildTotal Finset.univ)},
      e₀.toLinearMap ∘ₗ f = f' ∘ₗ e₀.toLinearMap →
        scalarEnd ι f' ∘ₗ F.toLinearMap = F.toLinearMap ∘ₗ scalarEnd ι f := fun {f f'} h =>
    TensorProduct.ext' fun p v => congrArg (p ⊗ₜ[k] ·) (LinearMap.congr_fun h v).symm
  refine ⟨e, fun a j b => ?_, ⟨hF, rfl⟩,
    fun c hc => (OperatorHomology.map_comp_act F.toLinearMap hF hc
      (commute_coeffMulX_extensionDifferential c _ _ _).symm
      (TensorProduct.ext' fun _ _ => rfl)).symm,
    fun i => (OperatorHomology.map_comp_act F.toLinearMap hF
      (T.commute_boxD_wedge T' lab (Fin.castAdd n i))
      ((T.tensor T').commute_labelledD_wedge lab i)
      (hscalar (boxHochschildEquiv_hochschildWedge hM i))).symm,
    fun g g' hg h h' => (OperatorHomology.map_comp_act F.toLinearMap hF h h'
      (hscalar (boxHochschildEquiv_hochschildEnd hM g g' hg))).symm⟩
  have hpiece : (extensionPiece
      (fun a b => (boxtimes M N).hochschildPiece Finset.univ a (j + n) b) a b).map F.toLinearMap =
      extensionPiece (ι := ι) (fun a b => (M.tensor N).hochschildPiece Finset.univ a j b)
        (a + 2 * n) b := by
    rw [extensionPiece, extensionPiece, Submodule.map_span]
    congr 1
    ext t
    constructor
    · rintro ⟨_, ⟨m, v, hv, rfl⟩, rfl⟩
      refine ⟨m, e₀ v, ?_, rfl⟩
      rw [add_right_comm, ← map_hochschildPiece_boxHochschildEquiv hM]
      exact Submodule.mem_map_of_mem hv
    · rintro ⟨m, v, hv, rfl⟩
      rw [add_right_comm, ← map_hochschildPiece_boxHochschildEquiv hM] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨_, ⟨m, w, hw, rfl⟩, rfl⟩
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨⟨F v.1, LinearMap.mem_ker.mpr <| by
      have := LinearMap.congr_fun hF v.1
      simpa [LinearMap.mem_ker.mp v.2] using this⟩, hpiece.le (Submodule.mem_map_of_mem hv), rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hz
    refine ⟨_, ⟨⟨F.symm v.1, LinearMap.mem_ker.mpr <| by
      have := LinearMap.congr_fun hF' v.1
      simpa [LinearMap.mem_ker.mp v.2] using this⟩, ?_, rfl⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext (F.apply_symm_apply v.1))⟩
    obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.mp (hpiece.symm.le hv)
    refine (?_ : F.symm v.1 = w) ▸ hw
    exact F.injective ((F.apply_symm_apply v.1).trans hw'.symm)

end TwistedAction

end Soergel

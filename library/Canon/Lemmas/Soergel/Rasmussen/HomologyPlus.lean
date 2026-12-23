import Canon.Lemmas.Soergel.Rasmussen.Complex

/-!
# The filtered complex on the Koszul homology of a balanced complex of bimodules

For a complex `M` of graded bimodules over the polynomial ring in `n` variables that is balanced
for the exponent `N + 1`, the operator `dTotal N`, the sum of the exterior multiplication by the
operators `π_i` and of the signed differential of `M`, anticommutes with the Koszul differential
`∂` of Hochschild homology and squares to zero. It induces a differential `differentialN` on the
homology `HomologyPlus` of `∂` on all Koszul chains. The chains are trigraded, and the classes
of the cycles of total degree `t`, weight `u` and Hochschild degree at least `q / 2` form the
filtration `filtrationN`; the differential raises `t` by one and preserves `u` and the
filtration.

A linear map between the Koszul chains of two complexes that carries cycles to cycles and
boundaries to boundaries induces a map on the homology of `∂` (`HomologyPlus.map`), which
commutes with the differentials and preserves the filtrations when the map of chains does.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n n' n'' : ℕ}

section Homology

variable (M : BimoduleComplex k n) (M' : BimoduleComplex k n') (M'' : BimoduleComplex k n'')

set_option backward.inferInstanceAs.wrap false in
/-- The homology of the Koszul differential of Hochschild homology on all the Koszul chains of
a complex of bimodules: the cycles modulo the boundaries, with no condition of degree. It is the
sum over all degrees of the Hochschild homology of the terms of the complex. -/
def HomologyPlus : Type :=
  ↥(LinearMap.ker M.hochschildDiff) ⧸
    (LinearMap.range M.hochschildDiff).submoduleOf (LinearMap.ker M.hochschildDiff)
deriving AddCommGroup, Module k

/-- The class of a Koszul cycle. -/
def HomologyPlus.mk : ↥(LinearMap.ker M.hochschildDiff) →ₗ[k] M.HomologyPlus :=
  Submodule.mkQ _

theorem HomologyPlus.mk_surjective : Function.Surjective (HomologyPlus.mk M) :=
  Submodule.mkQ_surjective _

theorem HomologyPlus.mk_eq_zero_iff (x : ↥(LinearMap.ker M.hochschildDiff)) :
    HomologyPlus.mk M x = 0 ↔
      (x : Finset (Fin n) → M.carrier) ∈ LinearMap.range M.hochschildDiff :=
  Submodule.Quotient.mk_eq_zero _

variable {M M' M''}

/-- A linear map between the Koszul chains of two complexes of bimodules carries cycles to
cycles and boundaries to boundaries. -/
def IsPlusMap (Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)) : Prop :=
  (∀ f, M.hochschildDiff f = 0 → M'.hochschildDiff (Φ f) = 0) ∧
    ∀ g, Φ (M.hochschildDiff g) ∈ LinearMap.range M'.hochschildDiff

/-- A map that commutes with the Koszul differentials carries cycles to cycles and boundaries
to boundaries. -/
theorem isPlusMap_of_comm {Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    (h : ∀ f, M'.hochschildDiff (Φ f) = Φ (M.hochschildDiff f)) : IsPlusMap Φ :=
  ⟨fun f hf => by rw [h, hf, map_zero], fun g => ⟨Φ g, h g⟩⟩

/-- A map that anticommutes with the Koszul differentials carries cycles to cycles and
boundaries to boundaries. -/
theorem isPlusMap_of_anticomm
    {Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    (h : ∀ f, M'.hochschildDiff (Φ f) + Φ (M.hochschildDiff f) = 0) : IsPlusMap Φ :=
  ⟨fun f hf => by
      have := h f
      rwa [hf, map_zero, add_zero] at this,
    fun g => ⟨-(Φ g), by rw [map_neg, neg_eq_iff_add_eq_zero]; exact h g⟩⟩

theorem IsPlusMap.id : IsPlusMap (M := M) (M' := M) LinearMap.id :=
  isPlusMap_of_comm fun _ => rfl

theorem IsPlusMap.comp
    {Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    {Ψ : (Finset (Fin n') → M'.carrier) →ₗ[k] (Finset (Fin n'') → M''.carrier)}
    (hΨ : IsPlusMap Ψ) (hΦ : IsPlusMap Φ) : IsPlusMap (Ψ ∘ₗ Φ) :=
  ⟨fun f hf => hΨ.1 _ (hΦ.1 f hf), fun g => by
    obtain ⟨g', hg'⟩ := hΦ.2 g
    rw [LinearMap.comp_apply, ← hg']
    exact hΨ.2 g'⟩

theorem IsPlusMap.add
    {Φ Ψ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    (hΦ : IsPlusMap Φ) (hΨ : IsPlusMap Ψ) : IsPlusMap (Φ + Ψ) :=
  ⟨fun f hf => by rw [LinearMap.add_apply, map_add, hΦ.1 f hf, hΨ.1 f hf, add_zero],
    fun g => add_mem (hΦ.2 g) (hΨ.2 g)⟩

theorem IsPlusMap.sub
    {Φ Ψ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    (hΦ : IsPlusMap Φ) (hΨ : IsPlusMap Ψ) : IsPlusMap (Φ - Ψ) :=
  ⟨fun f hf => by rw [LinearMap.sub_apply, map_sub, hΦ.1 f hf, hΨ.1 f hf, sub_zero],
    fun g => sub_mem (hΦ.2 g) (hΨ.2 g)⟩

/-- The map induced on the homology of the Koszul differentials by a linear map of Koszul
chains that carries cycles to cycles and boundaries to boundaries. -/
def HomologyPlus.map (Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier))
    (hΦ : IsPlusMap Φ) : M.HomologyPlus →ₗ[k] M'.HomologyPlus :=
  Submodule.mapQ _ _
    (Φ.restrict (p := LinearMap.ker M.hochschildDiff) (q := LinearMap.ker M'.hochschildDiff)
      (fun f hf => LinearMap.mem_ker.mpr (hΦ.1 f (LinearMap.mem_ker.mp hf))))
    (by
      rintro ⟨f, hf⟩ ⟨g, hg⟩
      change Φ f ∈ LinearMap.range M'.hochschildDiff
      rw [← show M.hochschildDiff g = f from hg]
      exact hΦ.2 g)

theorem HomologyPlus.map_mk (Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier))
    (hΦ : IsPlusMap Φ) (x : ↥(LinearMap.ker M.hochschildDiff)) :
    HomologyPlus.map Φ hΦ (HomologyPlus.mk M x) =
      HomologyPlus.mk M' ⟨Φ x, LinearMap.mem_ker.mpr (hΦ.1 x (LinearMap.mem_ker.mp x.2))⟩ :=
  rfl

/-- Equal maps of chains induce equal maps. -/
theorem HomologyPlus.map_congr
    {Φ Ψ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    (hΦ : IsPlusMap Φ) (hΨ : IsPlusMap Ψ) (h : ∀ f, Φ f = Ψ f) :
    HomologyPlus.map Φ hΦ = HomologyPlus.map Ψ hΨ := by
  have : Φ = Ψ := LinearMap.ext h
  subst this
  rfl

theorem HomologyPlus.map_id :
    HomologyPlus.map (M := M) (M' := M) LinearMap.id IsPlusMap.id = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := HomologyPlus.mk_surjective M x
  rfl

theorem HomologyPlus.map_comp
    {Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    {Ψ : (Finset (Fin n') → M'.carrier) →ₗ[k] (Finset (Fin n'') → M''.carrier)}
    (hΨ : IsPlusMap Ψ) (hΦ : IsPlusMap Φ) :
    HomologyPlus.map (Ψ ∘ₗ Φ) (hΨ.comp hΦ) = HomologyPlus.map Ψ hΨ ∘ₗ HomologyPlus.map Φ hΦ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := HomologyPlus.mk_surjective M x
  rfl

theorem HomologyPlus.map_add
    {Φ Ψ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    (hΦ : IsPlusMap Φ) (hΨ : IsPlusMap Ψ) :
    HomologyPlus.map (Φ + Ψ) (hΦ.add hΨ) = HomologyPlus.map Φ hΦ + HomologyPlus.map Ψ hΨ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := HomologyPlus.mk_surjective M x
  rfl

theorem HomologyPlus.map_sub
    {Φ Ψ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)}
    (hΦ : IsPlusMap Φ) (hΨ : IsPlusMap Ψ) :
    HomologyPlus.map (Φ - Ψ) (hΦ.sub hΨ) = HomologyPlus.map Φ hΦ - HomologyPlus.map Ψ hΨ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := HomologyPlus.mk_surjective M x
  rfl

end Homology

section Differential

variable (M : BimoduleComplex k n) (N : ℕ)

/-- The operator `dTotal N` carries cycles to cycles and boundaries to boundaries when the
complex is balanced. -/
theorem isPlusMap_dTotal (h : M.IsBalanced N) : IsPlusMap (M := M) (M' := M) (M.dTotal N) :=
  isPlusMap_of_anticomm (M.hochschildDiff_dTotal N h)

/-- The differential induced on the homology of the Koszul differential of a balanced complex
of bimodules by `dTotal N`, the sum of the exterior multiplication by the operators `π_i` and of
the signed differential of the complex. -/
def differentialN (h : M.IsBalanced N) : M.HomologyPlus →ₗ[k] M.HomologyPlus :=
  HomologyPlus.map (M.dTotal N) (M.isPlusMap_dTotal N h)

/-- The induced differential squares to zero. -/
theorem differentialN_comp_differentialN (h : M.IsBalanced N) :
    M.differentialN N h ∘ₗ M.differentialN N h = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := HomologyPlus.mk_surjective M x
  rw [LinearMap.comp_apply, differentialN, HomologyPlus.map_mk, HomologyPlus.map_mk,
    LinearMap.zero_apply]
  have h0 : M.dTotal N (M.dTotal N x) = 0 := M.dTotal_dTotal N x
  have : (⟨M.dTotal N (M.dTotal N x), LinearMap.mem_ker.mpr ((M.isPlusMap_dTotal N h).1 _
      (LinearMap.mem_ker.mp (LinearMap.mem_ker.mpr ((M.isPlusMap_dTotal N h).1 x
        (LinearMap.mem_ker.mp x.2)))))⟩ : ↥(LinearMap.ker M.hochschildDiff)) = 0 :=
    Subtype.ext h0
  rw [this, map_zero]

/-- The Koszul chains of total degree `t`, weight `u` and filtration degree at least `q`: the
value at a set `I` of `c` variables lies in the part of `M` of internal degree `u + 2 N c` and
homological degree `t - c`, and it vanishes unless `q ≤ 2 c`. -/
def chainPiece (t u q : ℤ) : Submodule k (Finset (Fin n) → M.carrier) where
  carrier := {f | ∀ I : Finset (Fin n),
    f I ∈ M.piece (u + 2 * (N : ℤ) * (I.card : ℤ)) (t - (I.card : ℤ)) ∧
      (2 * (I.card : ℤ) < q → f I = 0)}
  add_mem' := by
    intro f g hf hg I
    refine ⟨add_mem (hf I).1 (hg I).1, fun hI => ?_⟩
    rw [Pi.add_apply, (hf I).2 hI, (hg I).2 hI, add_zero]
  zero_mem' := fun I => ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' := by
    intro c f hf I
    refine ⟨Submodule.smul_mem _ c (hf I).1, fun hI => ?_⟩
    rw [Pi.smul_apply, (hf I).2 hI, smul_zero]

theorem mem_chainPiece {t u q : ℤ} {f : Finset (Fin n) → M.carrier} :
    f ∈ M.chainPiece N t u q ↔ ∀ I : Finset (Fin n),
      f I ∈ M.piece (u + 2 * (N : ℤ) * (I.card : ℤ)) (t - (I.card : ℤ)) ∧
        (2 * (I.card : ℤ) < q → f I = 0) :=
  Iff.rfl

/-- The pieces of the chains decrease with the filtration degree. -/
theorem chainPiece_le (t u : ℤ) {q q' : ℤ} (h : q ≤ q') :
    M.chainPiece N t u q' ≤ M.chainPiece N t u q :=
  fun _ hf I => ⟨(hf I).1, fun hI => (hf I).2 (lt_of_lt_of_le hI h)⟩

/-- The filtration of the homology of the Koszul differential: the classes of the cycles of
total degree `t`, weight `u` and filtration degree at least `q`. The filtration degree of a
chain supported on the sets of `c` variables is `2 c`. -/
def filtrationN (t u q : ℤ) : Submodule k M.HomologyPlus :=
  ((M.chainPiece N t u q).submoduleOf (LinearMap.ker M.hochschildDiff)).map (HomologyPlus.mk M)

theorem mem_filtrationN {t u q : ℤ} {x : M.HomologyPlus} :
    x ∈ M.filtrationN N t u q ↔ ∃ f ∈ M.chainPiece N t u q, ∃ hf : M.hochschildDiff f = 0,
      HomologyPlus.mk M ⟨f, LinearMap.mem_ker.mpr hf⟩ = x := by
  constructor
  · rintro ⟨⟨f, hf⟩, hmem, rfl⟩
    exact ⟨f, hmem, LinearMap.mem_ker.mp hf, rfl⟩
  · rintro ⟨f, hmem, hf, rfl⟩
    exact ⟨⟨f, LinearMap.mem_ker.mpr hf⟩, hmem, rfl⟩

/-- The filtration is decreasing. -/
theorem filtrationN_le (t u : ℤ) {q q' : ℤ} (h : q ≤ q') :
    M.filtrationN N t u q' ≤ M.filtrationN N t u q := by
  intro x hx
  obtain ⟨f, hmem, hf, rfl⟩ := (M.mem_filtrationN N).mp hx
  exact (M.mem_filtrationN N).mpr ⟨f, M.chainPiece_le N t u h hmem, hf, rfl⟩

/-- The filtration is constant below the degree zero. -/
theorem filtrationN_eq_of_nonpos (t u : ℤ) {q : ℤ} (h : q ≤ 0) :
    M.filtrationN N t u q = M.filtrationN N t u 0 := by
  refine le_antisymm ?_ (M.filtrationN_le N t u h)
  intro x hx
  obtain ⟨f, hmem, hf, rfl⟩ := (M.mem_filtrationN N).mp hx
  refine (M.mem_filtrationN N).mpr ⟨f, fun I => ⟨(hmem I).1, fun hI => ?_⟩, hf, rfl⟩
  have : (0 : ℤ) ≤ 2 * (I.card : ℤ) := by positivity
  omega

/-- The exterior multiplication by the operators `π_i` raises the total degree by one and
preserves the weight and the filtration. -/
theorem dMinus_mem_chainPiece {t u q : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.chainPiece N t u q) : M.dMinus N f ∈ M.chainPiece N (t + 1) u q := by
  intro I
  rw [dMinus_apply]
  constructor
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ ?_
    have hc : ((I.erase i).card : ℤ) = (I.card : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem hi]
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have h1 := M.arcOp_mem N i (hf (I.erase i)).1
    rw [hc] at h1
    rwa [show u + 2 * (N : ℤ) * ((I.card : ℤ) - 1) + 2 * (N : ℤ) = u + 2 * (N : ℤ) * (I.card : ℤ)
      by ring, show t - ((I.card : ℤ) - 1) = t + 1 - (I.card : ℤ) by ring] at h1
  · intro hI
    refine Finset.sum_eq_zero fun i hi => ?_
    have hc : ((I.erase i).card : ℤ) = (I.card : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem hi]
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    rw [(hf (I.erase i)).2 (by omega), map_zero, smul_zero]

/-- The signed differential of `M` raises the total degree by one and preserves the weight and
the filtration. -/
theorem vertSigned_mem_chainPiece {t u q : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.chainPiece N t u q) : M.vertSigned f ∈ M.chainPiece N (t + 1) u q := by
  intro I
  rw [vertSigned_apply]
  constructor
  · refine Submodule.smul_of_tower_mem _ _ ?_
    have h1 := M.d_mem _ _ _ (hf I).1
    rwa [show t - (I.card : ℤ) + 1 = t + 1 - (I.card : ℤ) by ring] at h1
  · intro hI
    rw [(hf I).2 hI, map_zero, smul_zero]

/-- The operator `dTotal N` raises the total degree by one and preserves the weight and the
filtration. -/
theorem dTotal_mem_chainPiece {t u q : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.chainPiece N t u q) : M.dTotal N f ∈ M.chainPiece N (t + 1) u q :=
  add_mem (M.dMinus_mem_chainPiece N hf) (M.vertSigned_mem_chainPiece N hf)

end Differential

section MapFiltration

variable {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}

/-- A map of chains that carries one piece of the chains into another induces a map that
carries the step of the filtration of the first into the step of the second. -/
theorem HomologyPlus.map_filtrationN_le
    (Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)) (hΦ : IsPlusMap Φ)
    {N N' : ℕ} {t u q t' u' q' : ℤ}
    (h : ∀ f ∈ M.chainPiece N t u q, Φ f ∈ M'.chainPiece N' t' u' q') :
    (M.filtrationN N t u q).map (HomologyPlus.map Φ hΦ) ≤ M'.filtrationN N' t' u' q' := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, hmem, hf, rfl⟩ := (M.mem_filtrationN N).mp hx
  exact (M'.mem_filtrationN N').mpr ⟨Φ f, h f hmem, hΦ.1 f hf, rfl⟩

/-- The induced differential raises the total degree by one and preserves the weight and the
filtration. -/
theorem differentialN_filtrationN_le (M : BimoduleComplex k n) (N : ℕ) (h : M.IsBalanced N)
    (t u q : ℤ) :
    M.filtrationN N t u q ≤ (M.filtrationN N (t + 1) u q).comap (M.differentialN N h) :=
  Submodule.map_le_iff_le_comap.mp
    (HomologyPlus.map_filtrationN_le _ _ fun _ hf => M.dTotal_mem_chainPiece N hf)

/-- A map of chains that commutes with the operators `dTotal` induces a map that commutes with
the induced differentials. -/
theorem HomologyPlus.map_comp_differentialN
    (Φ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → M'.carrier)) (hΦ : IsPlusMap Φ)
    {N N' : ℕ} (hM : M.IsBalanced N) (hM' : M'.IsBalanced N')
    (h : ∀ f, Φ (M.dTotal N f) = M'.dTotal N' (Φ f)) :
    HomologyPlus.map Φ hΦ ∘ₗ M.differentialN N hM =
      M'.differentialN N' hM' ∘ₗ HomologyPlus.map Φ hΦ := by
  rw [differentialN, differentialN, ← HomologyPlus.map_comp, ← HomologyPlus.map_comp]
  exact HomologyPlus.map_congr _ _ h

end MapFiltration

end BimoduleComplex

end Soergel

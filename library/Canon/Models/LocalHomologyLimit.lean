import Canon.Models.LocalHomologyPairs
import Canon.Models.ConvexLocalHomology

universe u

noncomputable section

open CategoryTheory Limits

namespace LocalHomologyLimit

section Elements

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- A chain map commutes with the differentials, elementwise. -/
theorem comm_apply {K L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L) (i j : ι)
    (x : K.X i) : (L.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((K.d i j).hom x) :=
  congrArg (fun f => f.hom x) (φ.comm i j)

/-- A composite of chain maps, elementwise in degree `n`. -/
theorem comp_f_apply {K L N : HomologicalComplex (ModuleCat.{u} R) c} {φ : K ⟶ L} {ψ : L ⟶ N}
    {χ : K ⟶ N} (h : φ ≫ ψ = χ) (n : ι) (x : K.X n) :
    (ψ.f n).hom ((φ.f n).hom x) = (χ.f n).hom x :=
  congrArg (fun f : K ⟶ N => (f.f n).hom x) h

variable (K : HomologicalComplex (ModuleCat.{u} R) c)

/-- Every homology class of a complex of modules is the class of a cycle. -/
theorem exists_homologyπ_eq (n : ι) (h : K.homology n) :
    ∃ z : K.cycles n, (K.homologyπ n).hom z = h :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance h

/-- An element of a complex of modules with zero differential is a cycle. -/
theorem exists_iCycles_eq (n : ι) (x : K.X n) (hx : (K.d n (c.next n)).hom x = 0) :
    ∃ z : K.cycles n, (K.iCycles n).hom z = x :=
  (ShortComplex.moduleCat_exact_iff (ShortComplex.mk _ _ (K.iCycles_d n (c.next n)))).1
    (ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (c.next n) rfl)) x hx

/-- A cycle whose homology class vanishes is a boundary. -/
theorem exists_d_eq_of_homologyπ_eq_zero (i n : ι) (hi : c.prev n = i) (z : K.cycles n)
    (hz : (K.homologyπ n).hom z = 0) : ∃ y : K.X i, (K.d i n).hom y = (K.iCycles n).hom z := by
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff
    (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ i n))).1
      (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i n hi)) z hz
  refine ⟨y, ?_⟩
  rw [← hy, ← K.toCycles_i i n]
  rfl

/-- A cycle that is a boundary has zero homology class. -/
theorem homologyπ_eq_zero_of_eq_d (i n : ι) (z : K.cycles n) (y : K.X i)
    (hy : (K.d i n).hom y = (K.iCycles n).hom z) : (K.homologyπ n).hom z = 0 := by
  have e : z = (K.toCycles i n).hom y :=
    (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
      (by rw [← hy, ← K.toCycles_i i n]; rfl)
  rw [e]
  exact congrArg (fun f => f.hom y) (K.toCycles_comp_homologyπ i n)

variable {K}

/-- The homology map of a chain map sends the class of a cycle to the class of its image. -/
theorem homologyMap_homologyπ {L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L) (n : ι)
    (z : K.cycles n) : (HomologicalComplex.homologyMap φ n).hom ((K.homologyπ n).hom z) =
      (L.homologyπ n).hom ((HomologicalComplex.cyclesMap φ n).hom z) :=
  congrArg (fun f => f.hom z) (HomologicalComplex.homologyπ_naturality φ n)

/-- The cycle map of a chain map is the chain map on underlying elements. -/
theorem iCycles_cyclesMap {L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L) (n : ι)
    (z : K.cycles n) : (L.iCycles n).hom ((HomologicalComplex.cyclesMap φ n).hom z) =
      (φ.f n).hom ((K.iCycles n).hom z) :=
  congrArg (fun f => f.hom z) (HomologicalComplex.cyclesMap_i φ n)

end Elements

section Core

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  {L Q : HomologicalComplex (ModuleCat.{u} R) c} {J : Type*}
  {Q' : J → HomologicalComplex (ModuleCat.{u} R) c}

/-- Let `p : L → Q` be onto in degree `n`, and `p = pⱼ ≫ rⱼ` for chain maps `pⱼ : L → Qⱼ`.
If every element of `L` in degree `next n` killed by `p` is killed by some `pⱼ`, then every
class of `H_n(Q)` is the image of a class of some `H_n(Qⱼ)`. -/
theorem exists_homologyMap_eq (p : L ⟶ Q) (p' : ∀ j, L ⟶ Q' j) (r : ∀ j, Q' j ⟶ Q)
    (hr : ∀ j, p' j ≫ r j = p) (n : ι) (hp : Function.Surjective (p.f n).hom)
    (hker : ∀ y : L.X (c.next n), (p.f (c.next n)).hom y = 0 →
      ∃ j, ((p' j).f (c.next n)).hom y = 0)
    (α : Q.homology n) : ∃ j, ∃ β, (HomologicalComplex.homologyMap (r j) n).hom β = α := by
  obtain ⟨z, rfl⟩ := exists_homologyπ_eq Q n α
  obtain ⟨x, hx⟩ := hp ((Q.iCycles n).hom z)
  obtain ⟨j, hj⟩ := hker ((L.d n (c.next n)).hom x) (by
    rw [← comm_apply, hx]
    exact congrArg (fun f => f.hom z) (Q.iCycles_d n (c.next n)))
  obtain ⟨w, hw⟩ := exists_iCycles_eq (Q' j) n (((p' j).f n).hom x) (by rw [comm_apply, hj])
  refine ⟨j, (((Q' j).homologyπ n).hom w), ?_⟩
  rw [homologyMap_homologyπ]
  congr 1
  refine (ModuleCat.mono_iff_injective (Q.iCycles n)).1 inferInstance ?_
  rw [iCycles_cyclesMap, hw, comp_f_apply (hr j), hx]

/-- Let `p₁ : L → Q₁` be onto in degree `n` and `p : L → Q` onto in degree `i = prev n`, with
`p₁ ≫ r = p`, and let `sⱼ : Q₁ → Qⱼ` with `p₁ ≫ sⱼ = pⱼ`. If every element of `L` in degree `n`
killed by `p` is killed by some `pⱼ`, then a class of `H_n(Q₁)` that dies in `H_n(Q)` dies in
some `H_n(Qⱼ)`. -/
theorem exists_homologyMap_eq_zero {Q₁ : HomologicalComplex (ModuleCat.{u} R) c} (p₁ : L ⟶ Q₁)
    (p : L ⟶ Q) (r : Q₁ ⟶ Q) (hr : p₁ ≫ r = p) (p' : ∀ j, L ⟶ Q' j) (s : ∀ j, Q₁ ⟶ Q' j)
    (hs : ∀ j, p₁ ≫ s j = p' j) (i n : ι) (hi : c.prev n = i)
    (hp₁ : Function.Surjective (p₁.f n).hom) (hp : Function.Surjective (p.f i).hom)
    (hker : ∀ y : L.X n, (p.f n).hom y = 0 → ∃ j, ((p' j).f n).hom y = 0)
    (β : Q₁.homology n) (hβ : (HomologicalComplex.homologyMap r n).hom β = 0) :
    ∃ j, (HomologicalComplex.homologyMap (s j) n).hom β = 0 := by
  obtain ⟨z, rfl⟩ := exists_homologyπ_eq Q₁ n β
  rw [homologyMap_homologyπ] at hβ
  obtain ⟨q, hq⟩ := exists_d_eq_of_homologyπ_eq_zero Q i n hi _ hβ
  obtain ⟨x, hx⟩ := hp₁ ((Q₁.iCycles n).hom z)
  obtain ⟨y, rfl⟩ := hp q
  obtain ⟨j, hj⟩ := hker (x - (L.d i n).hom y) (by
    rw [map_sub, ← comm_apply, hq, iCycles_cyclesMap, ← hx, comp_f_apply hr, sub_self])
  refine ⟨j, ?_⟩
  rw [homologyMap_homologyπ]
  refine homologyπ_eq_zero_of_eq_d _ i n _ (((p' j).f i).hom y) ?_
  rw [iCycles_cyclesMap, ← hx, comp_f_apply (hs j), comm_apply]
  rw [map_sub, sub_eq_zero] at hj
  exact hj.symm

end Core

section Space

open SingularExcision

variable (R : Type u) [CommRing R] {X : TopCat.{u}}

/-- The inclusion of pairs `(X, A) → (X, B)` for `A ⊆ B`. -/
def pairIncl {A B : Set X} (h : A ⊆ B) : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) (by ext; rfl)

/-- The chain map `C(A; R) → C(X; R)` of the inclusion of a subset `A ⊆ X`. -/
abbrev subsetChains (A : Set X) :=
  (TopCat.singularChainComplex R).map (TopPair.ofSubset A).map

/-- The chain map `C(X, A; R) → C(X, B; R)` of `pairIncl`. -/
abbrev relMap {A B : Set X} (h : A ⊆ B) :
    TopPair.singularChainComplex R (TopPair.ofSubset A) ⟶
      TopPair.singularChainComplex R (TopPair.ofSubset B) :=
  cokernel.map _ _ ((TopCat.singularChainComplex R).map (pairIncl h).hom.left)
    ((TopCat.singularChainComplex R).map (pairIncl h).hom.right)
    (by rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w])

/-- The homology map of `pairIncl` is the homology of `relMap`. -/
theorem singularHomologyMap_pairIncl {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    TopPair.singularHomologyMap R (pairIncl h) n =
      HomologicalComplex.homologyMap (relMap R h) n :=
  rfl

/-- `C(X) → C(X, A) → C(X, B)` is `C(X) → C(X, B)`. -/
theorem π_relMap {A B : Set X} (h : A ⊆ B) :
    cokernel.π (subsetChains R A) ≫ relMap R h = cokernel.π (subsetChains R B) :=
  (cokernel.π_desc _ _ _).trans ((congrArg (fun φ => φ ≫ cokernel.π (subsetChains R B))
    ((TopCat.singularChainComplex R).map_id X)).trans (Category.id_comp _))

/-- `C(A) → C(X) → C(X, A)` is degreewise short exact. -/
theorem shortExact_subsetChains (A : Set X) (n : ℕ) :
    ((ShortComplex.mk _ _ (cokernel.condition (subsetChains R A))).map
      (HomologicalComplex.eval _ _ n)).ShortExact := by
  have : Mono (subsetChains R A) := mono_chainsIncl (ModuleCat.of R R) X A
  exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (shortExact_cokernel (subsetChains R A)) n

/-- `C_n(X) → C_n(X, A)` is onto. -/
theorem surjective_π (A : Set X) (n : ℕ) :
    Function.Surjective ((cokernel.π (subsetChains R A)).f n).hom :=
  (shortExact_subsetChains R A n).moduleCat_surjective_g

/-- An `n`-chain of `X` that vanishes in `C_n(X, A)` is a chain of `A`. -/
theorem exists_of_π_eq_zero (A : Set X) (n : ℕ) (y : ((TopCat.singularChainComplex R).obj X).X n)
    (hy : ((cokernel.π (subsetChains R A)).f n).hom y = 0) :
    ∃ w, ((subsetChains R A).f n).hom w = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (shortExact_subsetChains R A n).exact y hy

/-- A chain of `A` vanishes in `C_n(X, A)`. -/
theorem π_subsetChains_apply (A : Set X) (n : ℕ) (w) :
    ((cokernel.π (subsetChains R A)).f n).hom (((subsetChains R A).f n).hom w) = 0 :=
  (comp_f_apply (cokernel.condition (subsetChains R A)) n w).trans
    (by rw [HomologicalComplex.zero_f]; rfl)

/-- The summands `R → C_n(Y; R)`, one for each singular simplex, span `C_n(Y; R)`. -/
theorem span_ιChainComplex (Y : TopCat.{u}) (n : ℕ) :
    Submodule.span R (⋃ σ, Set.range
      ((TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of R R) (n := n) σ).hom) = ⊤ := by
  set N := Submodule.span R (⋃ σ, Set.range
      ((TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of R R) (n := n) σ).hom)
  have h : ModuleCat.ofHom N.mkQ = (0 : _ ⟶ ModuleCat.of R (_ ⧸ N)) := by
    refine SSet.chainComplex_hom_ext fun σ => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    rw [comp_zero]
    exact (Submodule.Quotient.mk_eq_zero N).2
      (Submodule.subset_span (Set.mem_iUnion.2 ⟨σ, r, rfl⟩))
  rw [← N.ker_mkQ, ← ModuleCat.hom_ofHom N.mkQ, h, ModuleCat.hom_zero, LinearMap.ker_zero]

end Space

section Directed

open SingularExcision

variable (R : Type u) [CommRing R] {X : TopCat.{u}} {J : Type*} (U : J → Set X) (V : Set X)

/-- Let the open sets `U j` be directed under inclusion and cover `V`. Then every chain of `V`,
pushed into `X`, vanishes in `C(X, U k)` for some `k` with `U j ⊆ U k`, for any given `j`. -/
theorem exists_π_subsetChains_eq_zero (hU : ∀ j, IsOpen (U j)) (hd : Directed (· ⊆ ·) U)
    (hV : V ⊆ ⋃ j, U j) (n : ℕ)
    (w : ((TopCat.toSSet.obj (TopCat.of V)).chainComplex (ModuleCat.of R R)).X n)
    (j : J) : ∃ k, U j ⊆ U k ∧
      ((cokernel.π (subsetChains R (U k))).f n).hom (((subsetChains R V).f n).hom w) = 0 := by
  have key : w ∈ Submodule.span R (⋃ σ, Set.range
      ((TopCat.toSSet.obj (TopCat.of V)).ιChainComplex (R := ModuleCat.of R R) (n := n) σ).hom) :=
    (span_ιChainComplex R (TopCat.of V) n).symm ▸ Submodule.mem_top
  suffices h : ∀ j, ∃ k, U j ⊆ U k ∧
      ((subsetChains R V).f n ≫ (cokernel.π (subsetChains R (U k))).f n).hom w = 0 from h j
  intro j
  induction key using Submodule.span_induction generalizing j with
  | mem x hx =>
    obtain ⟨σ, r, rfl⟩ := Set.mem_iUnion.1 hx
    set σ' := (TopCat.toSSet.map (TopPair.ofSubset V).map).app _ σ
    have hσV : Set.range (X.toSSetObjEquiv _ σ') ⊆ V := range_simplex_subset V σ
    obtain ⟨k', hk'⟩ := (isCompact_range (X.toSSetObjEquiv _ σ').continuous).elim_directed_cover
      (hι := ⟨j⟩) U hU (hσV.trans hV) hd
    obtain ⟨k, hjk, hk'k⟩ := hd j k'
    obtain ⟨τ, hτ⟩ := exists_simplex_of_range_subset (U k) σ' (hk'.trans hk'k)
    refine ⟨k, hjk, ?_⟩
    have e₁ := congrArg (fun f => f.hom r)
      (SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopPair.ofSubset V).map)
        (R := ModuleCat.of R R) (x := σ))
    have e₂ := congrArg (fun f => f.hom r)
      (SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopPair.ofSubset (U k)).map)
        (R := ModuleCat.of R R) (x := τ))
    have e₃ : ((subsetChains R V).f n).hom
        (((TopCat.toSSet.obj (TopCat.of V)).ιChainComplex (R := ModuleCat.of R R) σ).hom r) =
        ((subsetChains R (U k)).f n).hom (((TopCat.toSSet.obj (TopCat.of (U k))).ιChainComplex
          (R := ModuleCat.of R R) τ).hom r) :=
      e₁.trans ((congrArg (fun s => ((TopCat.toSSet.obj X).ιChainComplex
        (R := ModuleCat.of R R) s).hom r) hτ.symm).trans e₂.symm)
    exact (congrArg ((cokernel.π (subsetChains R (U k))).f n).hom e₃).trans
      (π_subsetChains_apply R (U k) n _)
  | zero => exact ⟨j, subset_rfl, LinearMap.map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k₁, h₁, e₁⟩ := hx j
    obtain ⟨k₂, h₂, e₂⟩ := hy k₁
    have e₃ : ((subsetChains R V).f n ≫ (cokernel.π (subsetChains R (U k₂))).f n).hom x = 0 :=
      (comp_f_apply (π_relMap R h₂) n _).symm.trans
        ((congrArg ((relMap R h₂).f n).hom e₁).trans (LinearMap.map_zero _))
    exact ⟨k₂, h₁.trans h₂, (LinearMap.map_add _ x y).trans
      ((congrArg₂ (· + ·) e₃ e₂).trans (add_zero 0))⟩
  | smul a x _ hx =>
    obtain ⟨k, h, e⟩ := hx j
    exact ⟨k, h, (LinearMap.map_smul _ a x).trans ((congrArg (a • ·) e).trans (smul_zero a))⟩

/-- Let the open sets `U j` be directed under inclusion and cover `V`. An `n`-chain of `X` that
vanishes in `C(X, V)` vanishes in `C(X, U k)` for some `k` with `U j ⊆ U k`, for any `j`. -/
theorem exists_π_eq_zero_of_π_eq_zero (hU : ∀ j, IsOpen (U j)) (hd : Directed (· ⊆ ·) U)
    (hV : V ⊆ ⋃ j, U j) (n : ℕ) (y : ((TopCat.singularChainComplex R).obj X).X n)
    (hy : ((cokernel.π (subsetChains R V)).f n).hom y = 0) (j : J) :
    ∃ k, U j ⊆ U k ∧ ((cokernel.π (subsetChains R (U k))).f n).hom y = 0 := by
  obtain ⟨w, rfl⟩ := exists_of_π_eq_zero R V n y hy
  exact exists_π_subsetChains_eq_zero R U V hU hd hV n w j

/-- Relative singular homology commutes with directed unions, surjectivity: let the open sets
`U j ⊆ V` be directed under inclusion and cover `V`. Then every class of `H_n(X, V; R)` is the
image of a class of `H_n(X, U j; R)` for some `j`. -/
theorem exists_singularHomologyMap_eq [Nonempty J] (hU : ∀ j, IsOpen (U j))
    (hd : Directed (· ⊆ ·) U) (hUV : ∀ j, U j ⊆ V) (hV : V ⊆ ⋃ j, U j) (n : ℕ)
    (α : (TopPair.ofSubset V).singularHomology R n) :
    ∃ j β, (TopPair.singularHomologyMap R (pairIncl (hUV j)) n).hom β = α := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact exists_homologyMap_eq (cokernel.π (subsetChains R V))
    (fun j => cokernel.π (subsetChains R (U j))) (fun j => relMap R (hUV j))
    (fun j => π_relMap R (hUV j)) n (surjective_π R V n)
    (fun y hy => (exists_π_eq_zero_of_π_eq_zero R U V hU hd hV _ y hy j₀).imp fun _ h => h.2) α

/-- Relative singular homology commutes with directed unions, injectivity: let the open sets
`U j ⊆ V` be directed under inclusion and cover `V`. A class of `H_n(X, U j; R)` that vanishes
in `H_n(X, V; R)` already vanishes in `H_n(X, U k; R)` for some `k` with `U j ⊆ U k`. -/
theorem exists_singularHomologyMap_eq_zero (hU : ∀ j, IsOpen (U j)) (hd : Directed (· ⊆ ·) U)
    (hUV : ∀ j, U j ⊆ V) (hV : V ⊆ ⋃ j, U j) (n : ℕ) (j : J)
    (β : (TopPair.ofSubset (U j)).singularHomology R n)
    (hβ : (TopPair.singularHomologyMap R (pairIncl (hUV j)) n).hom β = 0) :
    ∃ k, ∃ h : U j ⊆ U k, (TopPair.singularHomologyMap R (pairIncl h) n).hom β = 0 := by
  obtain ⟨⟨k, h⟩, hk⟩ := exists_homologyMap_eq_zero
    (Q' := fun k : {k // U j ⊆ U k} => TopPair.singularChainComplex R (TopPair.ofSubset (U k.1)))
    (cokernel.π (subsetChains R (U j))) (cokernel.π (subsetChains R V)) (relMap R (hUV j))
    (π_relMap R (hUV j)) (fun k => cokernel.π (subsetChains R (U k.1)))
    (fun k => relMap R k.2) (fun k => π_relMap R k.2) (n + 1) n (ChainComplex.prev ℕ n)
    (surjective_π R _ n) (surjective_π R V (n + 1))
    (fun y hy => (exists_π_eq_zero_of_π_eq_zero R U V hU hd hV n y hy j).elim
      fun k h => ⟨⟨k, h.1⟩, h.2⟩) β hβ
  exact ⟨k, h, hk⟩

end Directed

section Metric

open LocalHomologyPairs Metric

variable (R : Type u) [CommRing R] {M : Type u} [MetricSpace M] {K : Set M}

/-- The restriction `H_k(M | L) → H_k(M | K)` is the homology map of `pairIncl`. -/
theorem restrict_eq_singularHomologyMap {K L : Set M} (h : K ⊆ L) (k : ℕ) :
    restrict R h k = (TopPair.singularHomologyMap R
      (pairIncl (X := TopCat.of M) (Set.compl_subset_compl.2 h)) k).hom :=
  rfl

/-- The complements of the closed `ε`-thickenings of a compact set `K` are open, directed under
inclusion, contained in `M ∖ K`, and cover `M ∖ K`. -/
theorem cthickening_compl_cover (hK : IsCompact K) :
    (∀ ε : {ε : ℝ // 0 < ε}, IsOpen (cthickening ε.1 K)ᶜ) ∧
    Directed (· ⊆ ·) (fun ε : {ε : ℝ // 0 < ε} => (cthickening ε.1 K)ᶜ) ∧
    (∀ ε : {ε : ℝ // 0 < ε}, (cthickening ε.1 K)ᶜ ⊆ Kᶜ) ∧
    Kᶜ ⊆ ⋃ ε : {ε : ℝ // 0 < ε}, (cthickening ε.1 K)ᶜ := by
  refine ⟨fun ε => isClosed_cthickening.isOpen_compl, fun a b =>
    ⟨⟨min a.1 b.1, lt_min a.2 b.2⟩, Set.compl_subset_compl.2 (cthickening_mono (min_le_left _ _) K),
      Set.compl_subset_compl.2 (cthickening_mono (min_le_right _ _) K)⟩,
    fun ε => Set.compl_subset_compl.2 (self_subset_cthickening K), fun x hx => ?_⟩
  have hx' : x ∉ ⋂ (δ : ℝ) (_ : 0 < δ), cthickening δ K := by
    rw [← closure_eq_iInter_cthickening, hK.isClosed.closure_eq]
    exact hx
  obtain ⟨δ, hδ, hxδ⟩ : ∃ δ, 0 < δ ∧ x ∉ cthickening δ K := by
    by_contra hc
    exact hx' (Set.mem_iInter₂.2 fun δ hδ => by_contra fun h => hc ⟨δ, hδ, h⟩)
  exact Set.mem_iUnion.2 ⟨⟨δ, hδ⟩, hxδ⟩

/-- A compact `K` and `ε > 0` give a finite `t ⊆ K` with `K ⊆ ⋃_{x ∈ t} B(x, ε)`. Then
`⋃_{x ∈ t} B̄(x, ε)` lies between `K` and the closed `ε`-thickening of `K`. -/
theorem exists_finite_closedBalls (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set M, t ⊆ K ∧ t.Finite ∧ K ⊆ ⋃ x ∈ t, ball x ε ∧
      K ⊆ ⋃ x ∈ t, closedBall x ε ∧ ⋃ x ∈ t, closedBall x ε ⊆ cthickening ε K := by
  obtain ⟨t, htK, htf, hKt⟩ := finite_cover_balls_of_compact hK hε
  exact ⟨t, htK, htf, hKt, hKt.trans (Set.iUnion₂_mono fun x _ => ball_subset_closedBall),
    Set.iUnion₂_subset fun x hx => closedBall_subset_cthickening (htK hx) ε⟩

/-- If `K ⊆ ⋃_{x ∈ t} B(x, ε)`, then `K` lies in the interior of `⋃_{x ∈ t} B̄(x, ε)`. -/
theorem subset_interior_closedBalls {t : Set M} {ε : ℝ} (h : K ⊆ ⋃ x ∈ t, ball x ε) :
    K ⊆ interior (⋃ x ∈ t, closedBall x ε) :=
  h.trans (interior_maximal (Set.iUnion₂_mono fun _ _ => ball_subset_closedBall)
    (isOpen_biUnion fun _ _ => isOpen_ball))

/-- For `K` compact in a metric space, every class of `H_k(M, M ∖ K; R)` is the restriction of a
class of `H_k(M, M ∖ K'; R)`. Here `K' = ⋃_{x ∈ t} B̄(x, ε)` for a finite `t ⊆ K` and an `ε > 0`
with `K ⊆ ⋃_{x ∈ t} B(x, ε)`. -/
theorem exists_restrict_eq_of_isCompact (hK : IsCompact K) (k : ℕ) (α : LH R M K k) :
    ∃ t : Set M, t ⊆ K ∧ t.Finite ∧ ∃ ε > 0, K ⊆ ⋃ x ∈ t, ball x ε ∧
      ∃ (h : K ⊆ ⋃ x ∈ t, closedBall x ε) (β : LH R M (⋃ x ∈ t, closedBall x ε) k),
        restrict R h k β = α := by
  obtain ⟨hU, hd, hUV, hV⟩ := cthickening_compl_cover hK
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨⟨ε, hε⟩, β, hβ⟩ :=
    exists_singularHomologyMap_eq R (X := TopCat.of M) _ _ hU hd hUV hV k α
  obtain ⟨t, htK, htf, hKt, hKB, hBc⟩ := exists_finite_closedBalls hK hε
  refine ⟨t, htK, htf, ε, hε, hKt, hKB, restrict R hBc k β, ?_⟩
  rw [restrict_comp]
  exact hβ

/-- For `K` compact in a metric space and `K ⊆ interior L`: if a class of `H_k(M, M ∖ L; R)`
restricts to `0` in `H_k(M, M ∖ K; R)`, then it already restricts to `0` over
`K' = ⋃_{x ∈ t} B̄(x, ε) ⊆ L`, for a finite `t ⊆ K` and an `ε > 0` with `K ⊆ ⋃_{x ∈ t} B(x, ε)`. -/
theorem exists_restrict_eq_zero_of_isCompact (hK : IsCompact K) {L : Set M}
    (hKL : K ⊆ interior L) (k : ℕ) (α : LH R M L k)
    (hα : restrict R (hKL.trans interior_subset) k α = 0) :
    ∃ t : Set M, t ⊆ K ∧ t.Finite ∧ ∃ ε > 0, K ⊆ ⋃ x ∈ t, ball x ε ∧
      ∃ (_ : K ⊆ ⋃ x ∈ t, closedBall x ε) (h : ⋃ x ∈ t, closedBall x ε ⊆ L),
        restrict R h k α = 0 := by
  obtain ⟨hU, hd, hUV, hV⟩ := cthickening_compl_cover hK
  obtain ⟨δ, hδ, hδL⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  have hδL' : cthickening δ K ⊆ L := hδL.trans interior_subset
  have h0 : restrict R (self_subset_cthickening K) k (restrict R hδL' k α) = 0 := by
    rw [restrict_comp]
    exact hα
  obtain ⟨⟨ε, hε⟩, hsub, hε0⟩ := exists_singularHomologyMap_eq_zero R (X := TopCat.of M) _ _
    hU hd hUV hV k ⟨δ, hδ⟩ (restrict R hδL' k α) h0
  have hεδ : cthickening ε K ⊆ cthickening δ K := Set.compl_subset_compl.1 hsub
  have h1 : restrict R hεδ k (restrict R hδL' k α) = 0 := hε0
  obtain ⟨t, htK, htf, hKt, hKB, hBc⟩ := exists_finite_closedBalls hK hε
  refine ⟨t, htK, htf, ε, hε, hKt, hKB, (hBc.trans hεδ).trans hδL', ?_⟩
  rw [← restrict_comp R hBc (hεδ.trans hδL'), ← restrict_comp R hεδ hδL', h1, map_zero]

end Metric

section Consequences

open LocalHomologyPairs Metric

variable (R : Type u) [CommRing R]

/-- For `K` compact in a metric space: if `H_i(M | K') = 0` for all `i > n` whenever `K'` is a
finite union of closed balls of one radius centred in `K`, then `H_i(M | K) = 0` for all `i > n`. -/
theorem vanishesAbove_of_isCompact {M : Type u} [MetricSpace M] {K : Set M} (hK : IsCompact K)
    (n : ℕ) (h : ∀ t : Set M, t ⊆ K → t.Finite → ∀ ε > 0,
      VanishesAbove R n (⋃ x ∈ t, closedBall x ε)) : VanishesAbove R n K := by
  intro i hi α
  obtain ⟨t, htK, htf, ε, hε, -, hKB, β, rfl⟩ := exists_restrict_eq_of_isCompact R hK i α
  rw [h t htK htf ε hε i hi β, map_zero]

/-- In a real normed space, the restriction `H_k(E | B̄(x, ε)) → H_k(E | y)` is injective for
every `y ∈ B̄(x, ε)`. -/
theorem restrict_closedBall_injective {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {ε : ℝ} (hy : y ∈ closedBall x ε) (k : ℕ) :
    Function.Injective (restrict R (Set.singleton_subset_iff.2 hy) k) :=
  (ConvexLocalHomology.bijective_restrict_of_starConvex R (starConvex_singleton y)
    ((convex_closedBall x ε).starConvex hy) (Set.mem_singleton y) (Set.singleton_subset_iff.2 hy)
    isBounded_closedBall k).1

/-- For `K` compact in a real normed space: if classes in degree `n` are detected by points over
every finite union of closed balls of one radius centred in `K`, then they are over `K`. -/
theorem detectedByPoints_of_isCompact {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (n : ℕ) (h : ∀ t : Set E, t ⊆ K → t.Finite → ∀ ε > 0,
      DetectedByPoints R n (⋃ x ∈ t, closedBall x ε)) : DetectedByPoints R n K := by
  intro α hα
  obtain ⟨t, htK, htf, ε, hε, -, hKB, β, rfl⟩ := exists_restrict_eq_of_isCompact R hK n α
  rw [h t htK htf ε hε β ?_, map_zero]
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hy
  obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.1 hx
  have hB : closedBall x ε ⊆ ⋃ x ∈ t, closedBall x ε :=
    Set.subset_biUnion_of_mem (u := fun z => closedBall z ε) hxt
  have h0 : restrict R hB n β = 0 := by
    apply restrict_closedBall_injective R (mem_closedBall_self hε.le) n
    rw [restrict_comp, map_zero]
    have hαx := hα x (htK hxt)
    rw [restrict_comp] at hαx
    exact hαx
  exact (restrict_comp R (Set.singleton_subset_iff.2 hyx) hB n β).symm.trans
    (by rw [h0, map_zero])

end Consequences

end LocalHomologyLimit

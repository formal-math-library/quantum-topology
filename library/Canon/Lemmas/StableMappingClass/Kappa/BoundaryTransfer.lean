/-
Transfers of a surface extension assembled from chains of the surface with boundary.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.ProjectionFormula
import Canon.Lemmas.StableMappingClass.GroupHomology.TransferExistence

/-!
# Transfers from a surface with boundary

Let `E` be an extension of `G` by a closed surface group with a section `s`, `U` the extension by
the free group of the surface less a disc at the section, `r : U → E` and `C` the extension by the
loop `c` round the disc.  The bar complex of `G` maps one degree up to the induced complex of `C`
by the loop, two degrees up to that of `U` with this as boundary, and pushing to `E` and closing
the loop in the section gives a transfer.

So the integral of a class along the fibre vanishes as soon as some cocycle of it vanishes on
the section and is the coboundary on `U` of a cochain that vanishes on `C`.

## Main definitions and results

* `StableMappingClass.inducedBarMap`: a homomorphism over `G` as a map of induced complexes.
* `StableMappingClass.BoundaryChains`: the chains, with `StableMappingClass.exists_boundaryChains`.
* `StableMappingClass.BoundaryChains.transfer`: the transfer.
* `StableMappingClass.BoundaryChains.π_eq_zero`: the vanishing.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable (k : Type u) [CommRing k] {E U C G : Type u} [Group E] [Group U] [Group C] [Group G]

/-- A map of groups on tuples, as a map of the induced bar complexes. -/
def inducedBarMap {E' : Type u} [Group E'] (ψ : E →* E') (n : ℕ) :
    Rep.free k G (Fin n → E) ⟶ Rep.free k G (Fin n → E') :=
  Rep.freeLift k G _ fun x => single (ψ ∘ x) (.single 1 1)

/-- The value of the map of induced complexes on a generator times a group element. -/
theorem inducedBarMap_single {E' : Type u} [Group E'] (ψ : E →* E') (n : ℕ) (x : Fin n → E)
    (γ : G) (r : k) :
    (inducedBarMap k ψ n).hom (single x (.single γ r)) = single (ψ ∘ x) (.single γ r) := by
  simp [inducedBarMap, ← Representation.IntertwiningMap.toLinearMap_apply]

/-- A map of groups over `G` gives a map of the induced bar complexes. -/
theorem inducedBarMap_comm {E' : Type u} [Group E'] {p : E →* G} {p' : E' →* G} {ψ : E →* E'}
    (h : p'.comp ψ = p) (n : ℕ) :
    inducedBarMap k ψ (n + 1) ≫ inducedBarD k p' n =
      inducedBarD k p n ≫ inducedBarMap k ψ n := by
  refine free_ext k G _ _ _ fun x => ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [inducedBarD_single, inducedBarMap_single, inducedBarD_single, map_add, map_sum,
    inducedBarMap_single, ← h]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [inducedBarMap_single, Fin.comp_contractNth _ _ (map_mul _)]

/-- Maps of groups compose to maps of the induced complexes. -/
theorem inducedBarMap_comp {E' E'' : Type u} [Group E'] [Group E''] (ψ : E →* E') (χ : E' →* E'')
    (n : ℕ) : inducedBarMap (G := G) k ψ n ≫ inducedBarMap k χ n =
      inducedBarMap k (χ.comp ψ) n := by
  refine free_ext k G _ _ _ fun x => ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [inducedBarMap_single, inducedBarMap_single, inducedBarMap_single]
  rfl

variable {k}

/-- Pulling back along a map of groups is composing. -/
theorem pullCochain_comp_inducedBarMap {α E' : Type u} [Group E'] {n : ℕ}
    (φ : Rep.free k G α ⟶ Rep.free k G (Fin n → E)) (ψ : E →* E') (f : (Fin n → E') → k) :
    pullCochain (φ ≫ inducedBarMap k ψ n) f = pullCochain φ fun x => f (ψ ∘ x) := by
  funext g
  change evalChain f ((inducedBarMap k ψ n).hom _) = _
  rw [evalChain_hom]
  refine congrFun (congrArg DFunLike.coe (congrArg evalChain (funext fun x => ?_))) _
  rw [inducedBarMap_single, evalChain_single, one_mul]

/-- The differential commutes with composing with a map of groups. -/
theorem d_comp_hom {E' : Type u} [Group E'] (ψ : E →* E') {n : ℕ} (f : (Fin n → E') → k) :
    inhomogeneousCochains.d (Rep.trivial k E k) n (fun x => f (ψ ∘ x)) =
      fun x => inhomogeneousCochains.d (Rep.trivial k E' k) n f (ψ ∘ x) := by
  funext x
  rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [Fin.comp_contractNth _ _ (map_mul _)]

/-- A sum of functions evaluates to the sum. -/
theorem evalChain_fun_add {α : Type u} (f f' : α → k) (v : α →₀ MonoidAlgebra k G) :
    evalChain (f + f') v = evalChain f v + evalChain f' v := by
  have h : evalChain (k := k) (G := G) (f + f') = evalChain f + evalChain f' :=
    Finsupp.lhom_ext' fun x => MonoidAlgebra.lhom_ext' fun γ => LinearMap.ext_ring <| by
      simp [evalChain_single]
  rw [h, LinearMap.add_apply]

/-- Pull-backs are additive in the map. -/
theorem pullCochain_add {α β : Type u} (φ φ' : Rep.free k G α ⟶ Rep.free k G β) (f : β → k) :
    pullCochain (φ + φ') f = pullCochain φ f + pullCochain φ' f :=
  funext fun _ => map_add (evalChain f) _ _

/-- The pull-back along a difference of maps is the difference of the pull-backs. -/
theorem pullCochain_sub {α β : Type u} (φ φ' : Rep.free k G α ⟶ Rep.free k G β) (f : β → k) :
    pullCochain (φ - φ') f = pullCochain φ f - pullCochain φ' f :=
  funext fun _ => map_sub (evalChain f) _ _

/-- The pull-back along a multiple of a map is the multiple of the pull-back. -/
theorem pullCochain_smul {α β : Type u} (c : k) (φ : Rep.free k G α ⟶ Rep.free k G β)
    (f : β → k) : pullCochain (c • φ) f = c • pullCochain φ f := by
  funext g
  change evalChain f ((c • φ).hom _) = _
  rw [Rep.smul_hom]
  exact map_smul (evalChain f) c _

/-- The pull-back of the zero function is zero. -/
theorem pullCochain_zero {α β : Type u} (φ : Rep.free k G α ⟶ Rep.free k G β) :
    pullCochain φ (0 : β → k) = 0 :=
  funext fun _ => evalChain_zero _

variable (pE : E →* G) (pU : U →* G) (pC : C →* G) (r : U →* E) (j : C →* U) (s : G →* E)

variable (k) in
/-- **The chains of a surface with boundary over `G`**: a loop map one degree up, a filling of its
image in `U` two degrees up and a filling of its image in `G`. -/
structure BoundaryChains where
  /-- The loop map. -/
  loop : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 1) → C)
  /-- The filling in the surface with boundary. -/
  fill : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → U)
  /-- The filling of the projected loop. -/
  cone : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → G)
  /-- The filling starts with the loop as boundary. -/
  fill_zero : fill 0 ≫ inducedBarD k pU 1 = loop 0 ≫ inducedBarMap k j 1
  /-- The filling bounds the loop map. -/
  fill_succ : ∀ n, fill (n + 1) ≫ inducedBarD k pU (n + 2) + barComplex.d k G n ≫ fill n =
    loop (n + 1) ≫ inducedBarMap k j (n + 2)
  /-- The cone starts with the projected loop as boundary. -/
  cone_zero : cone 0 ≫ inducedBarD k (MonoidHom.id G) 1 = loop 0 ≫ inducedBarMap k pC 1
  /-- The cone bounds the projected loop map. -/
  cone_succ : ∀ n, cone (n + 1) ≫ inducedBarD k (MonoidHom.id G) (n + 2) +
      barComplex.d k G n ≫ cone n = loop (n + 1) ≫ inducedBarMap k pC (n + 2)

variable {pE pU pC r j s}

/-- The boundary of a pair in the induced complex. -/
theorem inducedBarD_pair (p : C →* G) (a b : C) (γ : G) (t : k) :
    (inducedBarD k p 1).hom (single ![a, b] (.single γ t)) =
      single ![b] (.single (γ * p a) t) - single ![a * b] (.single γ t) +
        single ![a] (.single γ t) := by
  rw [inducedBarD_single, Fin.sum_univ_two,
    show (0 : Fin 2).contractNth (· * ·) ![a, b] = ![a * b] from
      funext fun i => by fin_cases i; rfl,
    show (1 : Fin 2).contractNth (· * ·) ![a, b] = ![a] from funext fun i => by fin_cases i; rfl,
    show (fun i : Fin 1 => ![a, b] i.succ) = ![b] from funext fun i => by fin_cases i; rfl]
  simp [sub_eq_add_neg]
  abel

/-- A commutation gives the boundary of the translate of a loop less the loop. -/
theorem inducedBarD_commute {p : C →* G} {c e : C} (hc : p c = 1) (hec : e * c = c * e) :
    (inducedBarD k p 1).hom (single ![e, c] (.single 1 1) - single ![c, e] (.single 1 1)) =
      translateChain k 1 (p e) (single ![c] (.single 1 1)) - single ![c] (.single 1 1) := by
  rw [map_sub, inducedBarD_pair, inducedBarD_pair, hc, hec]
  simp [translateChain]
  abel

/-- The constant loop extends to degree one. -/
theorem exists_loopMap_step (hpC : Function.Surjective pC)
    {c : C} (hc : pC c = 1) (hcentre : ∀ e, e * c = c * e) :
    ∃ ψ : Rep.free k G (Fin 1 → G) ⟶ Rep.free k G (Fin 2 → C),
      ψ ≫ inducedBarD k pC 1 = barComplex.d k G 0 ≫
        (Rep.freeLift k G _ (fun _ : Fin 0 → G => single ![c] (.single 1 1)) :
          Rep.free k G (Fin 0 → G) ⟶ Rep.free k G (Fin 1 → C)) := by
  choose e he using hpC
  refine ⟨Rep.freeLift k G _ fun g =>
    single ![e (g 0), c] (.single 1 1) - single ![c, e (g 0)] (.single 1 1),
    free_ext k G _ _ _ fun g => ?_⟩
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, freeLift_hom_single, map_one, one_smul]
  refine (inducedBarD_commute hc (hcentre _)).trans ?_
  rw [he (g 0), barComplex.d_single, map_add, map_sum, freeLift_hom_single]
  simp [translateChain, sub_eq_add_neg]

/-- **A loop map exists** for a central element of the kernel. -/
theorem exists_loopMap (hpC : Function.Surjective pC)
    (hvanC : ∀ i, 2 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k pC.ker k) i))
    {c : C} (hc : pC c = 1) (hcentre : ∀ e, e * c = c * e) :
    ∃ L : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 1) → C),
      (∀ x, (L 0).hom (gen k x) = single ![c] (.single 1 1)) ∧
        ∀ n, L (n + 1) ≫ inducedBarD k pC (n + 1) = barComplex.d k G n ≫ L n := by
  obtain ⟨L, hL₀, hL⟩ := exists_shiftedLift (P := fun n => Rep.free k G (Fin n → G))
    (C := fun n => Rep.free k G (Fin (n + 1) → C)) (fun n => barComplex.d k G n)
    (fun n => inducedBarD k pC (n + 1))
    (fun n => by rw [← barComplex.d_def, ← barComplex.d_def]; exact (barComplex k G).d_comp_d _ _ _)
    (fun n => inducedBarD_comp k pC (n + 1))
    (fun n => exact_inducedBarD k pC hpC (n + 1) (hvanC (n + 1 + 1) (by omega)))
    (Rep.freeLift k G (Rep.free k G (Fin 1 → C)) fun _ : Fin 0 → G =>
      single ![c] (.single 1 1))
    (exists_loopMap_step hpC hc hcentre)
  refine ⟨L, fun x => ?_, hL⟩
  rw [hL₀]
  refine (freeLift_hom_single (fun _ : Fin 0 → G => single ![c] (.single 1 1)) x 1 1).trans ?_
  rw [map_one, one_smul]
  rfl

/-- A chain map one degree up whose start bounds is filled in. -/
theorem exists_filling_of_chainMap {W : Type u} [Group W] {pW : W →* G}
    (hpW : Function.Surjective pW)
    (hvanW : ∀ i, 2 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k pW.ker k) i))
    (Φ : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 1) → W))
    (hΦ : ∀ n, Φ (n + 1) ≫ inducedBarD k pW (n + 1) = barComplex.d k G n ≫ Φ n)
    (hb : ∀ x, ∃ b, (inducedBarD k pW 1).hom b = (Φ 0).hom (gen k x)) :
    ∃ S : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → W),
      S 0 ≫ inducedBarD k pW 1 = Φ 0 ∧
        ∀ n, S (n + 1) ≫ inducedBarD k pW (n + 2) + barComplex.d k G n ≫ S n = Φ (n + 1) := by
  choose b hb using hb
  obtain ⟨S, h₀, hS⟩ := exists_shiftedLift_homotopy (P := fun n => Rep.free k G (Fin n → G))
    (C := fun n => Rep.free k G (Fin (n + 1) → W)) (fun n => barComplex.d k G n)
    (fun n => inducedBarD k pW (n + 1))
    (fun n => by rw [← barComplex.d_def, ← barComplex.d_def]; exact (barComplex k G).d_comp_d _ _ _)
    (fun n => inducedBarD_comp k pW (n + 1))
    (fun n => exact_inducedBarD k pW hpW (n + 1) (hvanW (n + 1 + 1) (by omega)))
    Φ (fun _ => 0) hΦ
    (fun n => by simp)
    ⟨Rep.freeLift k G _ b, free_ext k G _ _ _ fun x => by
      refine (congrArg (inducedBarD k pW 1).hom (Representation.freeLift_single_single
        (Rep.free k G (Fin 2 → W)).ρ x 1 1 b)).trans ?_
      rw [map_one, one_smul]
      refine (hb x).trans ?_
      rw [sub_zero]⟩
  refine ⟨S, ?_, fun n => ?_⟩
  · rw [← h₀, sub_zero]
  · rw [← hS n, sub_zero]

/-- A loop map whose start bounds is filled in. -/
theorem exists_filling {W : Type u} [Group W] {pW : W →* G} (hpW : Function.Surjective pW)
    (hvanW : ∀ i, 2 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k pW.ker k) i))
    {i : C →* W} (hi : pW.comp i = pC)
    (L : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 1) → C))
    (hL : ∀ n, L (n + 1) ≫ inducedBarD k pC (n + 1) = barComplex.d k G n ≫ L n)
    (hb : ∀ x, ∃ b, (inducedBarD k pW 1).hom b =
      (inducedBarMap k i 1).hom ((L 0).hom (gen k x))) :
    ∃ S : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → W),
      S 0 ≫ inducedBarD k pW 1 = L 0 ≫ inducedBarMap k i 1 ∧
        ∀ n, S (n + 1) ≫ inducedBarD k pW (n + 2) + barComplex.d k G n ≫ S n =
          L (n + 1) ≫ inducedBarMap k i (n + 2) :=
  exists_filling_of_chainMap hpW hvanW (fun n => L n ≫ inducedBarMap k i (n + 1))
    (fun n => by
      rw [Category.assoc, inducedBarMap_comm k hi, ← Category.assoc, hL, Category.assoc])
    hb

/-- **Boundary chains exist** when the kernels of `U` and `C` have no homology above degree one
and the loop bounds in the kernel of `U`. -/
theorem exists_boundaryChains (hpU : Function.Surjective pU)
    (hvanU : ∀ i, 2 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k pU.ker k) i))
    (hvanG : ∀ i, 2 ≤ i →
      Limits.IsZero (groupHomology (Rep.trivial k (MonoidHom.id G).ker k) i))
    (hpC : Function.Surjective pC)
    (hvanC : ∀ i, 2 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k pC.ker k) i))
    (hj : pU.comp j = pC) {c : C} (hc : pC c = 1) (hcentre : ∀ e, e * c = c * e)
    (hbound : ∃ b, (inducedBarD k pU 1).hom b = single ![j c] (.single 1 1)) :
    ∃ B : BoundaryChains k pU pC j,
      ∀ x, (B.loop 0).hom (gen k x) = single ![c] (.single 1 1) := by
  obtain ⟨L, hL₀, hL⟩ := exists_loopMap hpC hvanC hc hcentre
  have hjc : ∀ x, (inducedBarMap k j 1).hom ((L 0).hom (gen k x)) =
      single ![j c] (.single 1 1) := fun x => by
    rw [hL₀, inducedBarMap_single]
    congr 1
    funext i
    fin_cases i
    rfl
  obtain ⟨S, hS₀, hS⟩ := exists_filling hpU hvanU hj L hL fun x => by
    obtain ⟨b, hb⟩ := hbound
    exact ⟨b, hb.trans (hjc x).symm⟩
  obtain ⟨η, hη₀, hη⟩ := exists_filling (W := G) Function.surjective_id hvanG
    (MonoidHom.id_comp pC) L hL fun x => by
    refine ⟨single ![1, 1] (.single 1 1), ?_⟩
    rw [hL₀, inducedBarMap_single, inducedBarD_pair,
      show (⇑pC ∘ ![c] : Fin 1 → G) = ![1] by funext i; fin_cases i; exact hc]
    simp
  exact ⟨⟨L, S, η, hS₀, hS, hη₀, hη⟩, hL₀⟩

namespace BoundaryChains

variable (B : BoundaryChains k pU pC j)

/-- **The transfer**: the filling pushed to the closed surface, closed up in the section. -/
def transfer (r : U →* E) (s : G →* E) (n : ℕ) :
    Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → E) :=
  ((-1 : k) ^ n) • (B.fill n ≫ inducedBarMap k r (n + 2) - B.cone n ≫ inducedBarMap k s (n + 2))

/-- The transfer starts with a cycle. -/
theorem transfer_zero (hr : pE.comp r = pU) (hs : pE.comp s = MonoidHom.id G)
    (hrj : r.comp j = s.comp pC) : B.transfer r s 0 ≫ inducedBarD k pE 1 = 0 := by
  rw [transfer, pow_zero, one_smul, Preadditive.sub_comp, Category.assoc, Category.assoc,
    inducedBarMap_comm k hr, inducedBarMap_comm k hs, ← Category.assoc, ← Category.assoc,
    B.fill_zero, B.cone_zero, Category.assoc, Category.assoc, inducedBarMap_comp,
    inducedBarMap_comp, hrj, sub_self]

/-- The transfer is a map of complexes. -/
theorem transfer_comm (hr : pE.comp r = pU) (hs : pE.comp s = MonoidHom.id G)
    (hrj : r.comp j = s.comp pC) (n : ℕ) :
    B.transfer r s (n + 1) ≫ inducedBarD k pE (n + 2) =
      barComplex.d k G n ≫ B.transfer r s n := by
  rw [transfer, transfer, Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp,
    Preadditive.comp_sub, Category.assoc, Category.assoc, inducedBarMap_comm k hr,
    inducedBarMap_comm k hs, ← Category.assoc, ← Category.assoc,
    eq_sub_of_add_eq (B.fill_succ n), eq_sub_of_add_eq (B.cone_succ n), Preadditive.sub_comp,
    Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    inducedBarMap_comp, inducedBarMap_comp, hrj, sub_sub_sub_cancel_left, pow_succ, mul_neg_one,
    neg_smul, ← smul_neg, neg_sub]

/-- The pull-back along the transfer of a cochain that vanishes on the section. -/
theorem pullCochain_transfer {n : ℕ} (f : (Fin (n + 2) → E) → k)
    (hf : ∀ x : Fin (n + 2) → G, f (s ∘ x) = 0) :
    pullCochain (B.transfer r s n) f =
      ((-1 : k) ^ n) • pullCochain (B.fill n) fun x => f (r ∘ x) := by
  rw [transfer, pullCochain_smul, pullCochain_sub, pullCochain_comp_inducedBarMap,
    pullCochain_comp_inducedBarMap,
    show (fun x : Fin (n + 2) → G => f (s ∘ x)) = 0 from funext hf, pullCochain_zero, sub_zero]

/-- The pull-back of a coboundary along the filling in degree zero. -/
theorem pullCochain_fill_zero (h : (Fin 1 → U) → k) :
    pullCochain (B.fill 0) (inhomogeneousCochains.d (Rep.trivial k U k) 1 h) =
      pullCochain (B.loop 0) fun x => h (j ∘ x) := by
  funext g
  have h1 := congrArg (fun φ : Rep.free k G (Fin 0 → G) ⟶ Rep.free k G (Fin 1 → U) =>
    evalChain h (φ.hom (single g (.single 1 1)))) B.fill_zero
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h1
  rw [evalChain_inducedBarD] at h1
  exact h1.trans (congrFun (pullCochain_comp_inducedBarMap (B.loop 0) j h) g)

/-- The pull-back of a coboundary along the filling in positive degree. -/
theorem pullCochain_fill_succ (n : ℕ) (h : (Fin (n + 2) → U) → k) :
    pullCochain (B.fill (n + 1)) (inhomogeneousCochains.d (Rep.trivial k U k) (n + 2) h) +
        inhomogeneousCochains.d (Rep.trivial k G k) n (pullCochain (B.fill n) h) =
      pullCochain (B.loop (n + 1)) fun x => h (j ∘ x) := by
  funext g
  have h1 := congrArg (fun φ : Rep.free k G (Fin (n + 1) → G) ⟶ Rep.free k G (Fin (n + 2) → U) =>
    evalChain h (φ.hom (single g (.single 1 1)))) (B.fill_succ n)
  simp only [Rep.add_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.coe_add, Pi.add_apply, map_add] at h1
  rw [evalChain_inducedBarD, evalChain_hom (B.fill n), ← inducedBarD_id,
    evalChain_inducedBarD (MonoidHom.id G), evalChain_single, one_mul] at h1
  exact h1.trans (congrFun (pullCochain_comp_inducedBarMap (B.loop (n + 1)) j h) g)

/-- **Vanishing of the integral**: if a cochain vanishes on the section and is, on `U`, the
coboundary of a cochain that vanishes on `C`, a cocycle with the values of its pull-back along
the transfer has class zero. -/
theorem π_eq_zero {n : ℕ} (f : (Fin (n + 2) → E) → k)
    (hf : ∀ x : Fin (n + 2) → G, f (s ∘ x) = 0)
    (h : (Fin (n + 1) → U) → k)
    (hh : inhomogeneousCochains.d (Rep.trivial k U k) (n + 1) h = fun x => f (r ∘ x))
    (hC : ∀ x : Fin (n + 1) → C, h (j ∘ x) = 0)
    (w : cocycles (Rep.trivial k G k) n)
    (hw : iCocycles (Rep.trivial k G k) n w = pullCochain (B.transfer r s n) f) :
    π (Rep.trivial k G k) n w = 0 := by
  rw [B.pullCochain_transfer f hf, ← hh] at hw
  have hC' : (fun x : Fin (n + 1) → C => h (j ∘ x)) = 0 := funext hC
  cases n with
  | zero =>
    have h0 : w = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
      rw [hw, B.pullCochain_fill_zero, hC', pullCochain_zero, smul_zero, map_zero]
    rw [h0, map_zero]
  | succ i =>
    have h1 := B.pullCochain_fill_succ i h
    rw [hC', pullCochain_zero] at h1
    rw [← map_zero (π (Rep.trivial k G k) (i + 1)).hom]
    refine π_eq_of_sub_eq_d ((-1 : k) ^ i • pullCochain (B.fill i) h) ?_
    rw [hw, map_zero, sub_zero, eq_neg_of_add_eq_zero_left h1]
    funext g
    simp [pow_succ]

end BoundaryChains

end StableMappingClass

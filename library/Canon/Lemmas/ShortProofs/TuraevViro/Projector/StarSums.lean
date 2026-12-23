/-
The sums over the colourings of a link with a loop on one of its two sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.RouteMembers
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarEnd

/-!
# A loop on either side of a link

A disc of a link sweeps the route `γ` to the route `γ'`.  A loop that acts along one of the routes
by members of a conjugation, summed with the weights of the colourings that agree with a given
labelling of the other route, gives the same as a loop along the other route; when one of the
routes is empty, it gives the dimension of the loop times the sum without it.

## Main results

* `LinkData.Conjugation.sum_extensions_loop_comm`: two routes.
* `LinkData.Conjugation.sum_extensions_loop_first`: the second route is empty.
* `LinkData.Conjugation.sum_extensions_loop_second`: the first route is empty.
-/

universe w v u uJ uI uT uX uM

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Route

namespace LinkData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : Type} [DecidableEq U] {J : Type uJ} [Fintype J]
  {I : Type uI} [Fintype I] [DecidableEq I] {T : Type uT} {D : LinkData k C U J I T}
  {M : Type uM} [AddCommGroup M] [Module k M]

open Classical in
/-- A sum over labellings weighted by agreement is the term of the labelling that agrees. -/
theorem sum_agreeInd_smul {p a : U} {γ : Route U p a} {b c : J}
    {g : (U → J) × (Sym2 U → I)} {x₁ : D.Lab γ b c} (h : D.Agree γ x₁ g) (F : D.Lab γ b c → M) :
    ∑ x, D.agreeInd γ g x • F x = F x₁ := by
  rw [Finset.sum_eq_single x₁ (fun x _ hx => ?_) (fun h' => absurd (Finset.mem_univ _) h'),
    agreeInd, if_pos h, one_smul]
  rw [agreeInd, if_neg fun hx' => hx (D.agree_unique hx' h), zero_smul]

open Classical in
/-- No labelling with other colours at the ends agrees. -/
theorem agreeInd_eq_zero {p a : U} {γ : Route U p a} {b c : J} {g : (U → J) × (Sym2 U → I)}
    (h : g.1 p ≠ b ∨ g.1 a ≠ c) (x : D.Lab γ b c) : D.agreeInd γ g x = 0 :=
  if_neg fun hx => h.elim (fun h => h (D.agree_head hx)) fun h => h (agree_last hx)

variable {κ : C} (G : D.Conjugation κ) {g g' : (U → J) × (Sym2 U → I)}

namespace Conjugation

/-- The members along a simple route, between colourings with given labellings. -/
theorem sum_members_of_agree {p a : U} {γ : Route U p a} (hγ : γ.verts.Nodup) {A : Finset U}
    (hA : A = γ.verts.toFinset) {DD : Finset (U × U)} (hD : DD = γ.darts.toFinset) {b c b' c' : J}
    {x : D.Lab γ b c} (hx : D.Agree γ x g) {x' : D.Lab γ b' c'} (hx' : D.Agree γ x' g')
    (F : ∀ {b b' c c' : J}, G.Idx p b b' → G.Idx a c c' → M) :
    (∏ u ∈ A, D.dim (g'.1 u)) • ∑ s : ∀ u : A, G.Idx u (g.1 u) (g'.1 u),
        (∏ d ∈ DD, G.dartCoeff g g' s d) •
          F (s ⟨p, hA ▸ List.mem_toFinset.2 γ.head_mem⟩)
            (s ⟨a, hA ▸ List.mem_toFinset.2 γ.last_mem⟩) =
      (D.dim b' * D.dim c') • ∑ β : G.Idx p b b', ∑ α : G.Idx a c c',
        G.treeCoeff γ x x' β α • F β α := by
  obtain rfl := D.agree_head hx
  obtain rfl := D.agree_head hx'
  obtain rfl := agree_last hx
  obtain rfl := agree_last hx'
  exact G.sum_members_eq_treeCoeff hγ hA hD hx hx' fun β α => F β α

/-- The members along a closed route, between colourings with given labellings. -/
theorem sum_members_of_agree_closed {u a : U} {γ₀ : Route U u a} (hγ : γ₀.verts.Nodup)
    {A : Finset U} (hA : A = γ₀.verts.toFinset) {DD : Finset (U × U)}
    (hD : DD = (Route.cons a γ₀).darts.toFinset) {b b' : J}
    {x : D.Lab (Route.cons a γ₀) b b} (hx : D.Agree (Route.cons a γ₀) x g)
    {x' : D.Lab (Route.cons a γ₀) b' b'} (hx' : D.Agree (Route.cons a γ₀) x' g') :
    (∏ w ∈ A, D.dim (g'.1 w)) * ∑ s : ∀ w : A, G.Idx w (g.1 w) (g'.1 w),
        ∏ d ∈ DD, G.dartCoeff g g' s d =
      D.dim b' * ∑ α : G.Idx a b b', G.treeCoeff (Route.cons a γ₀) x x' α α := by
  obtain rfl := D.agree_head hx
  obtain rfl := D.agree_head hx'
  have h := G.sum_members_eq_treeCoeff_closed hγ hA hD hx hx' (fun _ => (1 : k))
  simpa only [smul_eq_mul, mul_one] using h

variable [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype U] [DecidableEq T]
  {R : Finset T} {g₀ gy gz : (U → J) × (Sym2 U → I)} (r : J → k) (hr : ∀ j, r j * r j = D.dim j)
  (wt : (U → J) × (Sym2 U → I) → k)

include hr in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype U] [DecidableEq T] in
/-- The roots have no zero. -/
theorem root_ne_zero (j : J) : r j ≠ 0 := fun h => D.dim_ne_zero j (by simpa [h] using (hr j).symm)

include hr in
open Classical in
/-- **A loop on either side**: with weights `wt` that differ from those of the sweep by the square
roots on the two routes, the loop along the first route before is the loop along the second
after. -/
theorem sum_extensions_loop_comm {p a : U} {γ γ' : Route U p a} (hsw : D.Sweeps γ' γ R)
    (hγ : γ.verts.Nodup) (hγ' : γ'.verts.Nodup)
    (hindep : ∀ b c (f : D.Lab γ' b c → k), ∑ z, f z • D.tree γ' z = 0 → f = 0)
    {A B : Finset U} (hA : A = γ.verts.toFinset) (hB : B = γ'.verts.toFinset)
    {DD DD' : Finset (U × U)} (hD : DD = γ.darts.toFinset) (hD' : DD' = γ'.darts.toFinset)
    {b c b' c' : J} {x : D.Lab γ b c} (hx : D.Agree γ x gy) {z' : D.Lab γ' b' c'}
    (hz : D.Agree γ' z' gz)
    (hwt : ∀ g ∈ D.extensions γ R g₀,
      wt g * ∏ u ∈ B, r (g.1 u) = D.sweepWeight γ R g * ∏ u ∈ A, r (g.1 u))
    (hvalid : ∀ g ∈ D.extensions γ R g₀, ∀ u v, s(u, v) ∈ γ'.edges →
      g.2 s(u, v) ∈ D.states u v (g.1 u) (g.1 v))
    (F : ∀ {b b' c c' : J}, G.Idx p b b' → G.Idx a c c' → M) :
    (∑ g ∈ D.extensions γ R g₀, if D.Agree γ' z' g then
        (wt g * ∏ u ∈ A, r (gy.1 u) * r (g.1 u)) • ∑ s : ∀ u : A, G.Idx u (gy.1 u) (g.1 u),
          (∏ d ∈ DD, G.dartCoeff gy g s d) • F (s ⟨p, hA ▸ List.mem_toFinset.2 γ.head_mem⟩)
            (s ⟨a, hA ▸ List.mem_toFinset.2 γ.last_mem⟩) else 0) =
      ∑ g ∈ D.extensions γ R g₀, if D.Agree γ x g then
        (wt g * ∏ u ∈ B, r (g.1 u) * r (gz.1 u)) • ∑ s : ∀ u : B, G.Idx u (g.1 u) (gz.1 u),
          (∏ d ∈ DD', G.dartCoeff g gz s d) • F (s ⟨p, hB ▸ List.mem_toFinset.2 γ'.head_mem⟩)
            (s ⟨a, hB ▸ List.mem_toFinset.2 γ'.last_mem⟩) else 0 := by
  obtain ⟨T₀, hT₀⟩ := hsw.exists_tree_comp
  let Mc : ∀ b c, D.Lab γ b c → D.Lab γ' b c → k := fun b c x z =>
    ∑ g ∈ D.extensions γ R g₀, D.agreeInd γ g x * D.agreeInd γ' g z * D.sweepWeight γ R g
  have hM : ∀ β α, ∑ x₁, G.treeCoeff γ x x₁ β α * Mc b' c' x₁ z' =
      ∑ z, Mc b c x z * G.treeCoeff γ' z z' β α := fun β α =>
    G.sum_treeCoeff_mul T₀ Mc (fun b c x => hT₀ g₀ b c x) hindep β α x z'
  have hcB : ∏ u ∈ B, r (gz.1 u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => root_ne_zero r hr _
  set cA := ∏ u ∈ A, r (gy.1 u) with hcA
  set cB := ∏ u ∈ B, r (gz.1 u) with hcB'
  let S : k := cA * cB⁻¹ * (D.dim b' * D.dim c')
  have hL : (∑ g ∈ D.extensions γ R g₀, if D.Agree γ' z' g then
      (wt g * ∏ u ∈ A, r (gy.1 u) * r (g.1 u)) • ∑ s : ∀ u : A, G.Idx u (gy.1 u) (g.1 u),
        (∏ d ∈ DD, G.dartCoeff gy g s d) • F (s ⟨p, hA ▸ List.mem_toFinset.2 γ.head_mem⟩)
          (s ⟨a, hA ▸ List.mem_toFinset.2 γ.last_mem⟩) else 0) =
      S • ∑ β : G.Idx p b b', ∑ α : G.Idx a c c',
        (∑ x₁, G.treeCoeff γ x x₁ β α * Mc b' c' x₁ z') • F β α := by
    simp only [Mc, Finset.mul_sum, Finset.sum_smul]
    simp only [Finset.sum_comm (t := D.extensions γ R g₀)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases hgz : D.Agree γ' z' g
    · have hb : g.1 p = b' := D.agree_head hgz
      have hc : g.1 a = c' := agree_last hgz
      obtain ⟨x₁, hx₁⟩ : ∃ x₁ : D.Lab γ b' c', D.Agree γ x₁ g := by
        subst hb hc
        exact exists_lab_agree γ fun u v huv => (D.mem_extensions.1 hg).2.2 u v
          (Finset.mem_union_left _ (List.mem_toFinset.2 huv))
      rw [if_pos hgz]
      have hBeq : ∏ u ∈ B, r (g.1 u) = cB := Finset.prod_congr rfl fun u hu => by
        rw [D.agree_verts hgz hz (List.mem_toFinset.1 (hB ▸ hu))]
      have hw : wt g * ∏ u ∈ A, r (gy.1 u) * r (g.1 u) =
          cA * cB⁻¹ * D.sweepWeight γ R g * ∏ u ∈ A, D.dim (g.1 u) := by
        have h := hwt g hg
        rw [hBeq] at h
        rw [Finset.prod_mul_distrib, ← hcA,
          show wt g = D.sweepWeight γ R g * (∏ u ∈ A, r (g.1 u)) * cB⁻¹ by
            rw [← h, mul_assoc, mul_inv_cancel₀ hcB, mul_one]]
        simp only [← hr, Finset.prod_mul_distrib]
        ring
      rw [hw, mul_smul, G.sum_members_of_agree hγ hA hD hx hx₁ F, smul_smul, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have he := sum_agreeInd_smul hx₁
        fun x' => (G.treeCoeff γ x x' β α * D.sweepWeight γ R g) • F β α
      simp only [smul_smul] at he
      rw [smul_smul]
      refine Eq.trans ?_ (congrArg (S • ·) (he.symm.trans (Finset.sum_congr rfl fun x' _ => ?_)))
      · rw [smul_smul]
        congr 1
        ring
      · rw [show D.agreeInd γ' g z' = 1 from if_pos hgz]
        congr 1
        ring
    · rw [if_neg hgz, Finset.sum_eq_zero, smul_zero]
      intro β _
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun x' _ => ?_
      rw [show D.agreeInd γ' g z' = 0 from if_neg hgz]
      simp
  have hR : (∑ g ∈ D.extensions γ R g₀, if D.Agree γ x g then
      (wt g * ∏ u ∈ B, r (g.1 u) * r (gz.1 u)) • ∑ s : ∀ u : B, G.Idx u (g.1 u) (gz.1 u),
        (∏ d ∈ DD', G.dartCoeff g gz s d) • F (s ⟨p, hB ▸ List.mem_toFinset.2 γ'.head_mem⟩)
          (s ⟨a, hB ▸ List.mem_toFinset.2 γ'.last_mem⟩) else 0) =
      S • ∑ β : G.Idx p b b', ∑ α : G.Idx a c c',
        (∑ z, Mc b c x z * G.treeCoeff γ' z z' β α) • F β α := by
    simp only [Mc, Finset.sum_mul, Finset.sum_smul]
    simp only [Finset.sum_comm (t := D.extensions γ R g₀)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases hgx : D.Agree γ x g
    · have hb : g.1 p = b := D.agree_head hgx
      have hc : g.1 a = c := agree_last hgx
      obtain ⟨z₁, hz₁⟩ : ∃ z₁ : D.Lab γ' b c, D.Agree γ' z₁ g := by
        subst hb hc
        exact exists_lab_agree γ' (hvalid g hg)
      rw [if_pos hgx]
      have hAeq : ∏ u ∈ A, r (g.1 u) = cA := Finset.prod_congr rfl fun u hu => by
        rw [D.agree_verts hgx hx (List.mem_toFinset.1 (hA ▸ hu))]
      have hw : wt g * ∏ u ∈ B, r (g.1 u) * r (gz.1 u) =
          cA * cB⁻¹ * D.sweepWeight γ R g * ∏ u ∈ B, D.dim (gz.1 u) := by
        rw [Finset.prod_mul_distrib, ← mul_assoc, hwt g hg, hAeq]
        simp only [← hr, Finset.prod_mul_distrib, ← hcB']
        field_simp
      rw [hw, mul_smul, G.sum_members_of_agree hγ' hB hD' hz₁ hz F, smul_smul, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have he := sum_agreeInd_smul hz₁
        fun z => (G.treeCoeff γ' z z' β α * D.sweepWeight γ R g) • F β α
      simp only [smul_smul] at he
      rw [smul_smul]
      refine Eq.trans ?_ (congrArg (S • ·) (he.symm.trans (Finset.sum_congr rfl fun z _ => ?_)))
      · rw [smul_smul]
        congr 1
        ring
      · rw [show D.agreeInd γ g x = 1 from if_pos hgx]
        congr 1
        ring
    · rw [if_neg hgx, Finset.sum_eq_zero, smul_zero]
      intro β _
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun z _ => ?_
      rw [show D.agreeInd γ g x = 0 from if_neg hgx]
      simp
  rw [hL, hR]
  simp only [hM]

include hr in
open Classical in
/-- **A loop along the first route, the second empty**: it multiplies the sum of the colourings
that agree with a labelling of the route by the count of the members. -/
theorem sum_extensions_loop_first {u a : U} {γ₀ : Route U u a}
    (hsw : D.Sweeps (Route.nil a) (Route.cons a γ₀) R) (hγ : γ₀.verts.Nodup)
    (hindep : ∀ b c (f : D.Lab (Route.nil a) b c → k),
      ∑ z, f z • D.tree (Route.nil a) z = 0 → f = 0)
    {A : Finset U} (hA : A = γ₀.verts.toFinset) {DD : Finset (U × U)}
    (hD : DD = (Route.cons a γ₀).darts.toFinset) {b : J} {x : D.Lab (Route.cons a γ₀) b b}
    (hx : D.Agree (Route.cons a γ₀) x gy)
    (hwt : ∀ g ∈ D.extensions (Route.cons a γ₀) R g₀,
      wt g = D.sweepWeight (Route.cons a γ₀) R g * D.dim (g.1 a) * ∏ w ∈ A, r (g.1 w))
    (dκ : k) (hcount : ∀ c, ∑ c', D.dim c' * (Fintype.card (G.Idx a c c') : k) = D.dim c * dκ) :
    ∑ g ∈ D.extensions (Route.cons a γ₀) R g₀,
        (wt g * ∏ w ∈ A, r (gy.1 w) * r (g.1 w)) * ∑ s : ∀ w : A, G.Idx w (gy.1 w) (g.1 w),
          ∏ d ∈ DD, G.dartCoeff gy g s d =
      dκ * ∑ g ∈ D.extensions (Route.cons a γ₀) R g₀,
        if D.Agree (Route.cons a γ₀) x g then wt g else 0 := by
  obtain ⟨T₀, hT₀⟩ := hsw.exists_tree_comp
  let γ := Route.cons a γ₀
  let Mc : ∀ b c, D.Lab γ b c → D.Lab (Route.nil a) b c → k := fun b c x z =>
    ∑ g ∈ D.extensions γ R g₀, D.agreeInd γ g x * D.agreeInd (Route.nil a) g z *
      D.sweepWeight γ R g
  let M₀ := Mc b b x (Lab.nil a b)
  set cA := ∏ w ∈ A, r (gy.1 w) with hcA
  have hM : ∀ b' (α : G.Idx a b b'),
      ∑ x₁, G.treeCoeff γ x x₁ α α * Mc b' b' x₁ (Lab.nil a b') = M₀ * (D.dim b')⁻¹ := by
    intro b' α
    rw [G.sum_treeCoeff_mul T₀ Mc (fun b c x => hT₀ g₀ b c x) hindep α α x (Lab.nil a b')]
    rw [Finset.sum_eq_single (Lab.nil a b : D.Lab (Route.nil a) b b)
      (fun z _ hz => absurd (by cases z; rfl) hz) (fun h => absurd (Finset.mem_univ _) h),
      treeCoeff, if_pos rfl]
  have hR : (∑ g ∈ D.extensions γ R g₀, if D.Agree γ x g then wt g else 0) =
      cA * D.dim b * M₀ := by
    simp only [M₀, Mc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases hgx : D.Agree γ x g
    · have hb : g.1 a = b := D.agree_head hgx
      have hAeq : ∏ w ∈ A, r (g.1 w) = cA := Finset.prod_congr rfl fun w hw => by
        rw [D.agree_verts hgx hx (List.mem_cons_of_mem _ (List.mem_toFinset.1 (hA ▸ hw)))]
      rw [if_pos hgx, hwt g hg, hb, hAeq, show D.agreeInd γ g x = 1 from if_pos hgx,
        show D.agreeInd (Route.nil a) g (Lab.nil a b) = 1 from if_pos hb]
      ring
    · rw [if_neg hgx, show D.agreeInd γ g x = 0 from if_neg hgx]
      ring
  rw [hR]
  calc _ = cA * ∑ b', D.dim b' * D.dim b' *
        ∑ α : G.Idx a b b', ∑ x₁, G.treeCoeff γ x x₁ α α * Mc b' b' x₁ (Lab.nil a b') := by
        simp only [Mc, Finset.mul_sum]
        simp only [Finset.sum_comm (t := D.extensions γ R g₀)]
        refine Finset.sum_congr rfl fun g hg => ?_
        obtain ⟨x₁, hx₁⟩ : ∃ x₁ : D.Lab γ (g.1 a) (g.1 a), D.Agree γ x₁ g :=
          exists_lab_agree γ fun u v huv => (D.mem_extensions.1 hg).2.2 u v
            (Finset.mem_union_left _ (List.mem_toFinset.2 huv))
        rw [Finset.sum_eq_single (g.1 a) (fun b' _ hb' => ?_)
          (fun h => absurd (Finset.mem_univ _) h)]
        · have h := G.sum_members_of_agree_closed hγ hA hD hx hx₁
          rw [Finset.prod_mul_distrib, ← hcA, hwt g hg]
          have hAd : ∏ w ∈ A, D.dim (g.1 w) = (∏ w ∈ A, r (g.1 w)) * ∏ w ∈ A, r (g.1 w) := by
            simp only [← hr, Finset.prod_mul_distrib]
          rw [hAd] at h
          refine Eq.trans (b := cA * D.dim (g.1 a) * D.dim (g.1 a) *
            (D.sweepWeight γ R g * ∑ α, G.treeCoeff γ x x₁ α α)) ?_ ?_
          · rw [← Finset.mul_sum]
            linear_combination (cA * D.sweepWeight γ R g * D.dim (g.1 a)) * h
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            have he := sum_agreeInd_smul hx₁
              fun x' => D.sweepWeight γ R g * G.treeCoeff γ x x' α α
            simp only [smul_eq_mul] at he
            rw [← he, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [show D.agreeInd (Route.nil a) g (Lab.nil a (g.1 a)) = 1 from if_pos rfl]
            ring
        · refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun x' _ => ?_
          rw [show D.agreeInd (Route.nil a) g (Lab.nil a b') = 0 from if_neg (Ne.symm hb')]
          ring
    _ = cA * M₀ * ∑ b', D.dim b' * (Fintype.card (G.Idx a b b') : k) := by
        rw [mul_assoc, Finset.mul_sum (a := M₀)]
        congr 1
        refine Finset.sum_congr rfl fun b' _ => ?_
        simp only [hM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have := D.dim_ne_zero b'
        field_simp
    _ = _ := by rw [hcount]; ring

include hr in
omit [DecidableEq T] in
open Classical in
/-- **A loop along the second route, the first empty**: with the morphism of an inserted
backtrack and a sweep, it multiplies the sum of the colourings that agree with a labelling of the
route by the count of the members. -/
theorem sum_extensions_loop_second {x₁ x₀ : U} {γ' : Route U x₁ x₀} (hγ : γ'.verts.Nodup)
    (T₀ : D.word (Route.nil x₀) ⟶ D.word (Route.cons x₀ γ'))
    (hT₀ : ∀ a : J, D.tree (Route.nil x₀) (Lab.nil x₀ a : D.Lab (Route.nil x₀) a a) ≫
        T₀ ▷ D.vertexObj x₀ a = ∑ z : D.Lab (Route.cons x₀ γ') a a,
          (∑ g ∈ D.extensions (Route.cons x₁ (Route.nil x₀)) R g₀,
            D.agreeInd (Route.cons x₀ γ') g z * (D.dim (g.1 x₁) *
              D.sweepWeight (Route.cons x₁ (Route.nil x₀)) R g)) • D.tree (Route.cons x₀ γ') z)
    (hindep : ∀ b c (f : D.Lab (Route.cons x₀ γ') b c → k),
      ∑ z, f z • D.tree (Route.cons x₀ γ') z = 0 → f = 0)
    {B : Finset U} (hB : B = γ'.verts.toFinset) {DD : Finset (U × U)}
    (hD : DD = (Route.cons x₀ γ').darts.toFinset) {b' : J}
    {z' : D.Lab (Route.cons x₀ γ') b' b'} (hz : D.Agree (Route.cons x₀ γ') z' gz)
    (hwt : ∀ g ∈ D.extensions (Route.cons x₁ (Route.nil x₀)) R g₀, wt g * ∏ w ∈ B, r (g.1 w) =
      D.sweepWeight (Route.cons x₁ (Route.nil x₀)) R g * D.dim (g.1 x₁) * D.dim (g.1 x₀))
    (hvalid : ∀ g ∈ D.extensions (Route.cons x₁ (Route.nil x₀)) R g₀, ∀ u v,
      s(u, v) ∈ (Route.cons x₀ γ').edges → g.2 s(u, v) ∈ D.states u v (g.1 u) (g.1 v))
    (dκ : k) (hcount : ∀ c', ∑ c, D.dim c * (Fintype.card (G.Idx x₀ c c') : k) = D.dim c' * dκ) :
    ∑ g ∈ D.extensions (Route.cons x₁ (Route.nil x₀)) R g₀,
        (wt g * ∏ w ∈ B, r (g.1 w) * r (gz.1 w)) * ∑ s : ∀ w : B, G.Idx w (g.1 w) (gz.1 w),
          ∏ d ∈ DD, G.dartCoeff g gz s d =
      dκ * ∑ g ∈ D.extensions (Route.cons x₁ (Route.nil x₀)) R g₀,
        if D.Agree (Route.cons x₀ γ') z' g then wt g else 0 := by
  let γ := Route.cons x₀ γ'
  let E := D.extensions (Route.cons x₁ (Route.nil x₀)) R g₀
  let sw := fun g => D.dim (g.1 x₁) * D.sweepWeight (Route.cons x₁ (Route.nil x₀)) R g
  let Mc : ∀ b c, D.Lab γ b c → k := fun b c z => ∑ g ∈ E, D.agreeInd γ g z * sw g
  let M₀ := Mc b' b' z'
  set cB := ∏ w ∈ B, r (gz.1 w) with hcB
  have hcB0 : cB ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => root_ne_zero r hr _
  have hM : ∀ b (α : G.Idx x₀ b b'),
      ∑ z, Mc b b z * G.treeCoeff γ z z' α α = M₀ * (D.dim b')⁻¹ := by
    intro b α
    rw [← G.sum_treeCoeff_mul T₀ (fun b c _ z => Mc b c z)
      (fun b c x => by cases x; exact hT₀ b) hindep α α (Lab.nil x₀ b) z']
    rw [Finset.sum_eq_single (Lab.nil x₀ b' : D.Lab (Route.nil x₀) b' b')
      (fun z _ hz => absurd (by cases z; rfl) hz) (fun h => absurd (Finset.mem_univ _) h),
      treeCoeff, if_pos rfl, mul_comm]
  have hR : (∑ g ∈ E, if D.Agree γ z' g then wt g else 0) = cB⁻¹ * D.dim b' * M₀ := by
    simp only [M₀, Mc, sw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases hgz : D.Agree γ z' g
    · have hBeq : ∏ w ∈ B, r (g.1 w) = cB := Finset.prod_congr rfl fun w hw => by
        rw [D.agree_verts hgz hz (List.mem_cons_of_mem _ (List.mem_toFinset.1 (hB ▸ hw)))]
      have h := hwt g hg
      rw [hBeq, D.agree_head hgz] at h
      rw [if_pos hgz, show D.agreeInd γ g z' = 1 from if_pos hgz]
      field_simp
      linear_combination h
    · rw [if_neg hgz, show D.agreeInd γ g z' = 0 from if_neg hgz]
      ring
  rw [hR]
  calc _ = cB⁻¹ * D.dim b' * ∑ b, D.dim b *
        ∑ α : G.Idx x₀ b b', ∑ z, Mc b b z * G.treeCoeff γ z z' α α := by
        simp only [Mc, sw, Finset.mul_sum, Finset.sum_mul]
        simp only [Finset.sum_comm (t := E)]
        refine Finset.sum_congr rfl fun g hg => ?_
        obtain ⟨z₁, hz₁⟩ : ∃ z₁ : D.Lab γ (g.1 x₀) (g.1 x₀), D.Agree γ z₁ g :=
          exists_lab_agree γ (hvalid g hg)
        rw [Finset.sum_eq_single (g.1 x₀) (fun b _ hb => ?_)
          (fun h => absurd (Finset.mem_univ _) h)]
        · have h := G.sum_members_of_agree_closed hγ hB hD hz₁ hz
          have hBd : ∏ w ∈ B, D.dim (gz.1 w) = cB * cB := by
            simp only [hcB, ← hr, Finset.prod_mul_distrib]
          rw [hBd] at h
          rw [Finset.prod_mul_distrib, ← mul_assoc, hwt g hg]
          refine Eq.trans (b := cB⁻¹ * D.dim b' * D.dim (g.1 x₀) *
            (sw g * ∑ α, G.treeCoeff γ z₁ z' α α)) ?_ ?_
          · simp only [sw, ← hcB, ← Finset.mul_sum]
            field_simp
            linear_combination (D.sweepWeight (Route.cons x₁ (Route.nil x₀)) R g *
              D.dim (g.1 x₁) * D.dim (g.1 x₀)) * h
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            have he := sum_agreeInd_smul hz₁ fun z => sw g * G.treeCoeff γ z z' α α
            simp only [smul_eq_mul] at he
            rw [← he, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [sw]
            ring
        · refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun z _ => ?_
          rw [agreeInd_eq_zero (Or.inl (Ne.symm hb)) z]
          ring
    _ = cB⁻¹ * M₀ * ∑ b, D.dim b * (Fintype.card (G.Idx x₀ b b') : k) := by
        rw [mul_assoc cB⁻¹, mul_assoc cB⁻¹, Finset.mul_sum, Finset.mul_sum (a := M₀)]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have := D.dim_ne_zero b'
        field_simp
    _ = _ := by rw [hcount]; ring

end Conjugation

end LinkData

end ShortProofs.TuraevViroExtended
